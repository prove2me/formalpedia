-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:09:22.084425+00:00
-- url     : https://prove2.me/submissions/3617928c-5dd2-4948-b060-e2c25e2db3a0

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

namespace HlawkaSeamLowStrip0110Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(11/25:ℚ), (57/160:ℚ), (91/800:ℚ), (9/100:ℚ)],![(100331627/500000000:ℚ), (200392243/500000000:ℚ), (19927613/50000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (19/50:ℚ), (9/100:ℚ), (9/100:ℚ)],![(89121439/500000000:ℚ), (41234373/100000000:ℚ), (25588337/62500000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (333/800:ℚ), (91/800:ℚ), (3/100:ℚ)],![(142694239/1000000000:ℚ), (104800669/250000000:ℚ), (87620617/200000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (3/50:ℚ), (3/50:ℚ)],![(23640981/200000000:ℚ), (223503357/500000000:ℚ), (434788381/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)],![(118357943/1000000000:ℚ), (440365933/1000000000:ℚ), (110319031/250000000:ℚ)]⟩,
  ⟨![(363/800:ℚ), (137/400:ℚ), (91/800:ℚ), (9/100:ℚ)],![(40043803/200000000:ℚ), (401207153/1000000000:ℚ), (49821729/125000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (43/400:ℚ), (9/100:ℚ)],![(38871747/200000000:ℚ), (161609/400000:ℚ), (80323753/200000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (91/800:ℚ), (67/800:ℚ)],![(12137367/62500000:ℚ), (201888899/500000000:ℚ), (40202433/100000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (9/25:ℚ), (9/100:ℚ), (9/100:ℚ)],![(89430953/500000000:ℚ), (204875427/500000000:ℚ), (10284681/25000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (317/800:ℚ), (91/800:ℚ), (3/100:ℚ)],![(28605757/200000000:ℚ), (409323251/1000000000:ℚ), (111911991/250000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (23/50:ℚ), (1/25:ℚ), (1/25:ℚ)],![(39795629/500000000:ℚ), (230755607/500000000:ℚ), (57362191/125000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (23/50:ℚ), (1/20:ℚ), (3/100:ℚ)],![(39795629/500000000:ℚ), (115104809/250000000:ℚ), (229994753/500000000:ℚ)]⟩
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

private def box_00000 : RayRectangle := box_0000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (28984249/33554432:ℚ) (7928949626712,7928949626727) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (38124615/33554432:ℚ) (12243201774101,12243201774121) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (12467215/16777216:ℚ) (6246235830145,6246235830168) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16892913/16777216:ℚ) (10109520505550,10109520505554) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (16661519/16777216:ℚ) (9890920406968,9890920406972) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (21112055/33554432:ℚ) (4798161078771,4798161078798) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (29219593/33554432:ℚ) (8031232929868,8031232929883) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (37889271/33554432:ℚ) (12123630690245,12123630690264) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (8584055/16777216:ℚ) (3457263470445,3457263470473) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (12387465/16777216:ℚ) (6183026004774,6183026004797) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (12778359/16777216:ℚ) (6495108481628,6495108481650) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (16972663/16777216:ℚ) (10185269096031,10185269096035) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_00000 : Fin 3 → ℚ := ![(14664793/16777216:ℚ), (469955/4194304:ℚ), (356233/4194304:ℚ)]

private def mixed_00000 : ℚ := (52937/1048576:ℚ)

private def form_00000 : CornerBilinear := cornerBilinearOf 0 shift_00000 mixed_00000

private theorem check_00000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000) (cross:=mixed_00000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000) (ps:=profiles) box_00000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00001 : RayRectangle := box_0000.half true true

private def box_000010 : RayRectangle := box_00001.half false false

private def pw22 := cornerPower qLo qHi (8860025/16777216:ℚ) (3635078169287,3635078169314) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (16305799/16777216:ℚ) (9558321475045,9558321475050) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (17248633/16777216:ℚ) (10448998919521,10448998919527) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw22,pw23,pw24,pw22]⟩

private def pw25 := cornerPower qLo qHi (5268543/8388608:ℚ) (4784522169928,4784522169954) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (7314369/8388608:ℚ) (8047742510391,8047742510406) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (7365695/8388608:ℚ) (8137432336442,8137432336457) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw25,pw26,pw27,pw27]⟩

private def pw28 := cornerPower qLo qHi (16370219/33554432:ℚ) (3206080893068,3206080893095) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (25572821/33554432:ℚ) (6501596127473,6501596127495) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (33147435/33554432:ℚ) (9808435847363,9808435847368) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (24758827/33554432:ℚ) (6176657582615,6176657582638) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw28,pw29,pw30,pw31]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_000010 : Fin 3 → ℚ := ![(17376299/8388608:ℚ), (7865327/4194304:ℚ), (109713/65536:ℚ)]

private def mixed_000010 : ℚ := (2510427/1048576:ℚ)

private def form_000010 : CornerBilinear := cornerBilinearOf 0 shift_000010 mixed_000010

private theorem check_000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000010) (cross:=mixed_000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000010) (ps:=profiles) box_000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw32,pw32,pw33] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000011 : RayRectangle := box_00001.half false true

private def pw34 := cornerPower qLo qHi (13284305/33554432:ℚ) (2302467827399,2302467827424) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (20270127/33554432:ℚ) (4498442096615,4498442096643) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (30061521/33554432:ℚ) (8401088669298,8401088669311) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw34,pw35,pw36,pw36]⟩

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_000011 : Fin 3 → ℚ := ![(19402675/16777216:ℚ), (1374343/2097152:ℚ), (1950795/4194304:ℚ)]

private def mixed_000011 : ℚ := (205037/262144:ℚ)

private def form_000011 : CornerBilinear := cornerBilinearOf 0 shift_000011 mixed_000011

private theorem check_000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000011) (cross:=mixed_000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000011) (ps:=profiles) box_000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw19,pw21,pw32] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_split box_00001 false check_000010 check_000011

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 true check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half false true

private def box_00010 : RayRectangle := box_0001.half false false

private def pw38 := cornerPower qLo qHi (15378353/33554432:ℚ) (2903696370253,2903696370281) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (26564687/33554432:ℚ) (6905787023793,6905787023814) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (40544177/33554432:ℚ) (13497396176246,13497396176276) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw38,pw39,pw38,pw40]⟩

private def pw41 := cornerPower qLo qHi (9472933/33554432:ℚ) (1347208756362,1347208756383) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (15692891/33554432:ℚ) (2998389077207,2998389077235) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (26250149/33554432:ℚ) (6776637893269,6776637893289) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (34638757/33554432:ℚ) (10517006636183,10517006636189) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_00010 : Fin 3 → ℚ := ![(18455687/16777216:ℚ), (1152631/2097152:ℚ), (2202759/4194304:ℚ)]

private def mixed_00010 : ℚ := (961165/1048576:ℚ)

private def form_00010 : CornerBilinear := cornerBilinearOf 0 shift_00010 mixed_00010

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010) (cross:=mixed_00010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010) (ps:=profiles) box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw19,pw33,pw46] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_00011 : RayRectangle := box_0001.half false true

private def pw47 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (45861/131072:ℚ) (1893005381816,1893005381841) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (85211/131072:ℚ) (5053466651200,5053466651227) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (176933/131072:ℚ) (16088623705538,16088623705593) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw48,pw49,pw48,pw50]⟩

private def pw51 := cornerPower qLo qHi (2590771/16777216:ℚ) (517767034090,517767034104) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (5797837/16777216:ℚ) (1856149195456,1856149195480) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (10979379/16777216:ℚ) (5106715298892,5106715298918) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (19367987/16777216:ℚ) (12555833122477,12555833122499) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw47,pw7,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_00011 : Fin 3 → ℚ := ![(3849971/4194304:ℚ), (-750541/4194304:ℚ), (914867/4194304:ℚ)]

private def mixed_00011 : ℚ := (-326727/1048576:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw56,pw56,pw57] (by decide +kernel) (gx:=gap4Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw58 := cornerPower qLo qHi (3126393/8388608:ℚ) (2092240670132,2092240670157) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (7359367/8388608:ℚ) (8126354627087,8126354627101) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (9417849/8388608:ℚ) (12013321620763,12013321620781) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw58,pw59,pw60,pw58]⟩

private def pw61 := cornerPower qLo qHi (7861983/33554432:ℚ) (1002601693100,1002601693118) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (17303841/33554432:ℚ) (3500685490298,3500685490326) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (33027807/33554432:ℚ) (9752390086620,9752390086625) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (24639199/33554432:ℚ) (6129422931967,6129422931991) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_00100 : Fin 3 → ℚ := ![(3591361/4194304:ℚ), (3537175/8388608:ℚ), (-717931/2097152:ℚ)]

private def mixed_00100 : ℚ := (-51961/524288:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt12 pt7 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw21,pw66,pw33] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw67 := cornerPower qLo qHi (2233253/8388608:ℚ) (1227551365290,1227551365311) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (6155355/8388608:ℚ) (6122414390459,6122414390482) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (10621861/8388608:ℚ) (14537028334682,14537028334721) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw67,pw68,pw69,pw67]⟩

private def pw70 := cornerPower qLo qHi (1478221/16777216:ℚ) (212762666084,212762666092) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (6910387/16777216:ℚ) (2451572077715,2451572077741) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (18255437/16777216:ℚ) (11432054336449,11432054336462) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (9866829/16777216:ℚ) (4311209312016,4311209312043) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw47,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_00101 : Fin 3 → ℚ := ![(429909/524288:ℚ), (1206019/4194304:ℚ), (-1022109/2097152:ℚ)]

private def mixed_00101 : ℚ := (-1332981/2097152:ℚ)

private def form_00101 : CornerBilinear := cornerBilinearOf 0 shift_00101 mixed_00101

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101) (cross:=mixed_00101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101) (ps:=profiles) box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw33,pw75,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def pw76 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (11337009/33554432:ℚ) (1790953055575,1790953055599) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (18023119/33554432:ℚ) (3734109203523,3734109203551) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (32308529/33554432:ℚ) (9417915217074,9417915217081) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (28114225/33554432:ℚ) (7555047459127,7555047459144) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw76,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (3795019/16777216:ℚ) (948194187917,948194187935) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (6690741/16777216:ℚ) (2329220333891,2329220333917) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (14280779/16777216:ℚ) (7746461157606,7746461157622) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (16377931/16777216:ℚ) (9625425368599,9625425368604) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw76,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw74.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_0011000 : Fin 3 → ℚ := ![(15164801/16777216:ℚ), (80067/524288:ℚ), (139329/1048576:ℚ)]

private def mixed_0011000 : ℚ := (64401/524288:ℚ)

private def form_0011000 : CornerBilinear := cornerBilinearOf 0 shift_0011000 mixed_0011000

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011000) (cross:=mixed_0011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011000) (ps:=profiles) box_0011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt16 pt9 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw87,pw88,pw89] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0011001 : RayRectangle := box_001100.half true true

private def pw90 := cornerPower qLo qHi (5741481/33554432:ℚ) (609211517963,609211517977) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (11035735/33554432:ℚ) (1716107677712,1716107677735) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (30907305/33554432:ℚ) (8778790068563,8778790068573) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw90,pw91,pw92,pw92]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw45.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_0011001 : Fin 3 → ℚ := ![(19954019/16777216:ℚ), (1331685/1048576:ℚ), (234383/262144:ℚ)]

private def mixed_0011001 : ℚ := (1626469/524288:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt13 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw94,pw21,pw21] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half false false

private def pw95 := cornerPower qLo qHi (3801245/16777216:ℚ) (950660907237,950660907255) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (6684515/16777216:ℚ) (2325785970621,2325785970647) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (12189853/16777216:ℚ) (6027423948124,6027423948147) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (18481309/16777216:ℚ) (11657052807778,11657052807793) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (3940533/33554432:ℚ) (335487179999,335487180010) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (8642379/33554432:ℚ) (1164856174640,1164856174660) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (29106357/33554432:ℚ) (7981958822082,7981958822098) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (33300661/33554432:ℚ) (9880395272388,9880395272392) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw103.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_0011010 : Fin 3 → ℚ := ![(15324339/16777216:ℚ), (365699/2097152:ℚ), (300921/2097152:ℚ)]

private def mixed_0011010 : ℚ := (69495/524288:ℚ)

private def form_0011010 : CornerBilinear := cornerBilinearOf 0 shift_0011010 mixed_0011010

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011010) (cross:=mixed_0011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011010) (ps:=profiles) box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw55,pw105,pw66] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0011011 : RayRectangle := box_001101.half false true

private def pw106 := cornerPower qLo qHi (2215535/33554432:ℚ) (134683466638,134683466645) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (6173073/33554432:ℚ) (683374442092,683374442108) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (27381359/33554432:ℚ) (7245292228552,7245292228571) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (35769967/33554432:ℚ) (11066550383256,11066550383266) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw47,pw15,![pw106,pw107,pw108,pw109]⟩

private def gap8Cap : ℚ := 4*(pw85.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw85 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011011 : Fin 3 → ℚ := ![(2003343/2097152:ℚ), (133513/262144:ℚ), (1228297/4194304:ℚ)]

private def mixed_0011011 : ℚ := (347975/262144:ℚ)

private def form_0011011 : CornerBilinear := cornerBilinearOf 0 shift_0011011 mixed_0011011

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011011) (cross:=mixed_0011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011011) (ps:=profiles) box_0011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt11 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw86,pw19,pw20] (by decide +kernel) (gx:=gap8Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw110 := cornerPower qLo qHi (4907095/33554432:ℚ) (474979109944,474979109956) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (16064425/33554432:ℚ) (3111678620539,3111678620566) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (34267223/33554432:ℚ) (10338776646308,10338776646313) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (21684311/33554432:ℚ) (5005925145420,5005925145447) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (902537/8388608:ℚ) (292011439172,292011439182) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (2243191/8388608:ℚ) (1236220670057,1236220670077) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (8242569/8388608:ℚ) (9725479022555,9725479022560) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (7193993/8388608:ℚ) (7838834173945,7838834173961) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw114,pw115,pw116,pw117]⟩

private def shift_0011100 : Fin 3 → ℚ := ![(17782639/16777216:ℚ), (232557/262144:ℚ), (394687/1048576:ℚ)]

private def mixed_0011100 : ℚ := (823555/524288:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt22 pt18 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw65,pw32,pw105] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw118 := cornerPower qLo qHi (540585/33554432:ℚ) (14399356336,14399356340) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (7848023/33554432:ℚ) (999781524435,999781524454) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (34095017/33554432:ℚ) (10256548924372,10256548924377) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (25706409/33554432:ℚ) (6555508736647,6555508736668) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw47,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_0011101 : Fin 3 → ℚ := ![(1862743/2097152:ℚ), (1778447/4194304:ℚ), (-2091321/2097152:ℚ)]

private def mixed_0011101 : ℚ := (-559455/262144:ℚ)

private def form_0011101 : CornerBilinear := cornerBilinearOf 0 shift_0011101 mixed_0011101

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011101) (cross:=mixed_0011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011101) (ps:=profiles) box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt15 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw16,pw123,pw19] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw124 := cornerPower qLo qHi (2211615/33554432:ℚ) (134305967581,134305967588) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (6176993/33554432:ℚ) (684062370154,684062370169) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (31571743/33554432:ℚ) (9079786350484,9079786350493) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw124,pw125,pw126,pw126]⟩

private def pw127 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_00111100 : Fin 3 → ℚ := ![(16263795/16777216:ℚ), (550517/1048576:ℚ), (770649/2097152:ℚ)]

private def mixed_00111100 : ℚ := (402415/262144:ℚ)

private def form_00111100 : CornerBilinear := cornerBilinearOf 0 shift_00111100 mixed_00111100

private theorem check_00111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111100) (cross:=mixed_00111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111100) (ps:=profiles) box_00111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt23 pt20 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw93,pw21,pw21] (by decide +kernel) (gx:=gap7Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw128 := cornerPower qLo qHi (161683/8388608:ℚ) (19131491494,19131491498) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (886893/8388608:ℚ) (284029857288,284029857298) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (7501715/8388608:ℚ) (8376890077359,8376890077372) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (8550291/8388608:ℚ) (10307205073008,10307205073013) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw47,pw17,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_00111101 : Fin 3 → ℚ := ![(15855145/16777216:ℚ), (21637/65536:ℚ), (528349/2097152:ℚ)]

private def mixed_00111101 : ℚ := (160115/262144:ℚ)

private def form_00111101 : CornerBilinear := cornerBilinearOf 0 shift_00111101 mixed_00111101

private theorem check_00111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111101) (cross:=mixed_00111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111101) (ps:=profiles) box_00111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt25 pt21 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw132,pw88,pw123] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw133 := cornerPower qLo qHi (950589/16777216:ℚ) (105677925575,105677925582) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (4292291/16777216:ℚ) (1152533295674,1152533295693) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (16679229/16777216:ℚ) (9907588834936,9907588834939) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (13533501/16777216:ℚ) (7113896897055,7113896897075) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw15,pw85,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (86849/2097152:ℚ) (64299958705,64299958710) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (306367/2097152:ℚ) (474178070651,474178070664) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (2052929/2097152:ℚ) (9667843686466,9667843686471) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (1921857/2097152:ℚ) (8707949698375,8707949698387) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw17,pw85,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw142 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw142.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111100 : Fin 3 → ℚ := ![(8860057/8388608:ℚ), (2472497/2097152:ℚ), (278371/262144:ℚ)]

private def mixed_001111100 : ℚ := (886939/131072:ℚ)

private def form_001111100 : CornerBilinear := cornerBilinearOf 0 shift_001111100 mixed_001111100

private theorem check_001111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111100) (cross:=mixed_001111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111100) (ps:=profiles) box_001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw132,pw21,pw88] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw143 := cornerPower qLo qHi (64273/33554432:ℚ) (492621791,492621794) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (4130031/33554432:ℚ) (361415302810,361415302821) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (33618705/33554432:ℚ) (10030376717998,10030376718001) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (29424401/33554432:ℚ) (8120638079678,8120638079693) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw17,pw47,![pw143,pw144,pw145,pw146]⟩

private def gap10Cap : ℚ := 4*(pw141.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw141 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001111101 : Fin 3 → ℚ := ![(16365177/16777216:ℚ), (202605/262144:ℚ), (-241453/1048576:ℚ)]

private def mixed_001111101 : ℚ := (17641/65536:ℚ)

private def form_001111101 : CornerBilinear := cornerBilinearOf 0 shift_001111101 mixed_001111101

private theorem check_001111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111101) (cross:=mixed_001111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111101) (ps:=profiles) box_001111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt24 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw132,pw32,pw105] (by decide +kernel) (gx:=gap7Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def box_0011111100 : RayRectangle := box_001111110.half false false

private def pw147 := cornerPower qLo qHi (1397171/33554432:ℚ) (64857282292,64857282297) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (4894285/33554432:ℚ) (473015359375,473015359387) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (30757299/33554432:ℚ) (8711355311206,8711355311217) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (32854451/33554432:ℚ) (9671383285934,9671383285939) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw85,pw17,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (646091/33554432:ℚ) (19101446262,19101446266) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3548213/33554432:ℚ) (284111202641,284111202651) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (32103371/33554432:ℚ) (9323305229244,9323305229251) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw85,pw85,![pw151,pw152,pw153,pw153]⟩

private def pw154 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_0011111100 : Fin 3 → ℚ := ![(15999685/16777216:ℚ), (188017/524288:ℚ), (368447/1048576:ℚ)]

private def mixed_0011111100 : ℚ := (70951/65536:ℚ)

private def form_0011111100 : CornerBilinear := cornerBilinearOf 0 shift_0011111100 mixed_0011111100

private theorem check_0011111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111100) (cross:=mixed_0011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111100) (ps:=profiles) box_0011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw127,pw21,pw21] (by decide +kernel) (gx:=gap9Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0011111101 : RayRectangle := box_001111110.half false true

private def pw155 := cornerPower qLo qHi (27737/16777216:ℚ) (390096954,390096957) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (1020839/16777216:ℚ) (118320991923,118320991930) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (15756377/16777216:ℚ) (9052912515960,9052912515969) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (16804953/16777216:ℚ) (10026216124124,10026216124128) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw47,pw85,![pw155,pw156,pw157,pw158]⟩

private def shift_0011111101 : Fin 3 → ℚ := ![(2030179/2097152:ℚ), (617781/1048576:ℚ), (228659/524288:ℚ)]

private def mixed_0011111101 : ℚ := (79911/32768:ℚ)

private def form_0011111101 : CornerBilinear := cornerBilinearOf 0 shift_0011111101 mixed_0011111101

private theorem check_0011111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111101) (cross:=mixed_0011111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111101) (ps:=profiles) box_0011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt26 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw122,pw88,pw32] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_split box_001111110 false check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw159 := cornerPower qLo qHi (255761/33554432:ℚ) (4397271097,4397271101) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (2352913/33554432:ℚ) (148157964976,148157964984) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (33298671/33554432:ℚ) (9879459466137,9879459466140) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (31201519/33554432:ℚ) (8911609541083,8911609541093) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw85,pw47,![pw159,pw160,pw161,pw162]⟩

private def shift_0011111110 : Fin 3 → ℚ := ![(16201421/16777216:ℚ), (364271/524288:ℚ), (570183/1048576:ℚ)]

private def mixed_0011111110 : ℚ := (423459/65536:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw122,pw32,pw88] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw163 := cornerPower qLo qHi (156871/16777216:ℚ) (6078972540,6078972544) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1415993/16777216:ℚ) (198742651694,198742651703) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (16409799/16777216:ℚ) (9655127096635,9655127096640) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (15885511/16777216:ℚ) (9170789814244,9170789814253) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw85,pw141,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (207713/33554432:ℚ) (3161907501,3161907504) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (1256289/33554432:ℚ) (54802058075,54802058079) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (32298143/33554432:ℚ) (9413117174865,9413117174872) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (33346719/33554432:ℚ) (9902063388189,9902063388192) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw47,pw141,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw172 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw172.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw172 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111110 : Fin 3 → ℚ := ![(4076579/4194304:ℚ), (596283/1048576:ℚ), (261101/524288:ℚ)]

private def mixed_00111111110 : ℚ := (34581/16384:ℚ)

private def form_00111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111110 mixed_00111111110

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111110) (cross:=mixed_00111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111110) (ps:=profiles) box_00111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt34 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw103,pw21,pw32] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw173 := cornerPower qLo qHi (13851/8388608:ℚ) (389317053,389317056) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (510437/8388608:ℚ) (118327421701,118327421707) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (8140315/8388608:ℚ) (9534947727615,9534947727621) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw141,pw141,![pw173,pw174,pw175,pw175]⟩

private def pw176 := cornerPower qLo qHi (593185/33554432:ℚ) (16682400596,16682400599) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1641761/33554432:ℚ) (83753277078,83753277084) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (32961247/33554432:ℚ) (9721258052463,9721258052468) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (31912671/33554432:ℚ) (9235679200342,9235679200350) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw141,pw47,![pw176,pw177,pw178,pw179]⟩

private def gap12Cap : ℚ := 4*(pw171.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw171 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111110 : Fin 3 → ℚ := ![(15846607/16777216:ℚ), (11679/32768:ℚ), (-203387/524288:ℚ)]

private def mixed_001111111110 : ℚ := (-39543/8192:ℚ)

private def form_001111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111110 mixed_001111111110

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111110) (cross:=mixed_001111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111110) (ps:=profiles) box_001111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt33 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw154,pw21,pw21] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def box_0011111111110 : RayRectangle := box_001111111111.half true false

private def pw180 := cornerPower qLo qHi (24255/8388608:ℚ) (946142914,946142917) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (417471/8388608:ℚ) (86038548852,86038548858) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (8233281/8388608:ℚ) (9708115156435,9708115156440) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (8102209/8388608:ℚ) (9464300674075,9464300674081) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw141,pw171,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower qLo qHi (444473/33554432:ℚ) (10558245989,10558245993) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (968761/33554432:ℚ) (36299240513,36299240517) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (32585671/33554432:ℚ) (9546279996868,9546279996874) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (33109959/33554432:ℚ) (9790865579054,9790865579059) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw47,pw171,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw189 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw189.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111110 : Fin 3 → ℚ := ![(16095983/16777216:ℚ), (92499/524288:ℚ), (3173/32768:ℚ)]

private def mixed_0011111111110 : ℚ := (-5271/512:ℚ)

private def form_0011111111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111111110 mixed_0011111111110

private theorem check_0011111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111110) (cross:=mixed_0011111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111110) (ps:=profiles) box_0011111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt38 pt35 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw142,pw21,pw21] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0011111111111 : RayRectangle := box_001111111111.half true true

private def box_00111111111110 : RayRectangle := box_0011111111111.half false false

private def pw190 := cornerPower qLo qHi (182921/33554432:ℚ) (2584991112,2584991116) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (1231497/33554432:ℚ) (53097872203,53097872208) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (32847223/33554432:ℚ) (9668011161678,9668011161683) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw171,pw171,![pw190,pw191,pw192,pw192]⟩

private def pw193 := cornerPower qLo qHi (603455/33554432:ℚ) (17142494258,17142494262) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (1127743/33554432:ℚ) (46184340936,46184340941) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (32950977/33554432:ℚ) (9716457749013,9716457749018) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (32426689/33554432:ℚ) (9472565339072,9472565339078) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw171,pw47,![pw193,pw194,pw195,pw196]⟩

private def gap14Cap : ℚ := 4*(pw188.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw188 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111111110 : Fin 3 → ℚ := ![(16163491/16777216:ℚ), (125937/131072:ℚ), (-82759/262144:ℚ)]

private def mixed_00111111111110 : ℚ := (75631/4096:ℚ)

private def form_00111111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111111110 mixed_00111111111110

private theorem check_00111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111110) (cross:=mixed_00111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111110) (ps:=profiles) box_00111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt37 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw142,pw21,pw21] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_00111111111111 : RayRectangle := box_0011111111111.half false true

private def pw197 := cornerPower qLo qHi (692773/33554432:ℚ) (21334686959,21334686963) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (32861659/33554432:ℚ) (9674746511659,9674746511664) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw47,pw47,![pw197,pw197,pw198,pw198]⟩

private def shift_00111111111111 : Fin 3 → ℚ := ![(16084443/16777216:ℚ), (86413/131072:ℚ), (3461/65536:ℚ)]

private def mixed_00111111111111 : ℚ := (86117/2048:ℚ)

private def form_00111111111111 : CornerBilinear := cornerBilinearOf 0 shift_00111111111111 mixed_00111111111111

private theorem check_00111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111111) (cross:=mixed_00111111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111111) (ps:=profiles) box_00111111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt39 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw142,pw21,pw21] (by decide +kernel) (gx:=gap14Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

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

private def pw199 := cornerPower qLo qHi (1046559/16777216:ℚ) (123080610308,123080610315) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (7342049/16777216:ℚ) (2698688821528,2698688821555) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (26212383/16777216:ℚ) (20283575291932,20283575292031) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw199,pw200,pw201,pw199]⟩

private def pw202 := cornerPower qLo qHi (1899719/33554432:ℚ) (105549415174,105549415180) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (48431929/33554432:ℚ) (17890162926339,17890162926412) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (14877497/33554432:ℚ) (2755240498679,2755240498706) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw202,pw202,pw203,pw204]⟩

private def gap15Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw205 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def pw206 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(429909/524288:ℚ), (1206019/4194304:ℚ), (1379045/2097152:ℚ)]

private def mixed_0100 : ℚ := (1983733/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 0 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt43 pt15 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw18,pw205,pw206] (by decide +kernel) (gx:=gap0Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def box_01010 : RayRectangle := box_0101.half true false

private def box_010100 : RayRectangle := box_01010.half false false

private def pw207 := cornerPower qLo qHi (341977/33554432:ℚ) (6968610558,6968610561) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (8046631/33554432:ℚ) (1040178811265,1040178811283) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (42285017/33554432:ℚ) (14427406655039,14427406655077) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (17119193/33554432:ℚ) (3441663399387,3441663399414) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (430857/8388608:ℚ) (90451944130,90451944136) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (10054903/8388608:ℚ) (13326543017721,13326543017749) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (5860599/8388608:ℚ) (5664289332317,5664289332342) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw211,pw211,pw212,pw213]⟩

private def gap16Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw214 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw215 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_010100 : Fin 3 → ℚ := ![(1862743/2097152:ℚ), (1778447/4194304:ℚ), (2280743/4194304:ℚ)]

private def mixed_010100 : ℚ := (87613/262144:ℚ)

private def form_010100 : CornerBilinear := cornerBilinearOf 0 shift_010100 mixed_010100

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010100) (cross:=mixed_010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010100) (ps:=profiles) box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt45 pt24 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw214,pw75,pw215] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_010101 : RayRectangle := box_01010.half false true

private def box_0101010 : RayRectangle := box_010101.half true false

private def box_01010100 : RayRectangle := box_0101010.half false false

private def pw216 := cornerPower qLo qHi (44135/8388608:ℚ) (2443533108,2443533111) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1092711/8388608:ℚ) (395380845826,395380845838) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (9393049/8388608:ℚ) (11963220514753,11963220514770) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (6247321/8388608:ℚ) (6268029255391,6268029255413) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (1623397/33554432:ℚ) (82273307515,82273307520) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (36125339/33554432:ℚ) (11241315332354,11241315332366) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (27736731/33554432:ℚ) (7394897064019,7394897064037) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw220,pw220,pw221,pw222]⟩

private def gap17Cap : ℚ := 4*(pw85.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw85 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010100 : Fin 3 → ℚ := ![(16365177/16777216:ℚ), (202605/262144:ℚ), (-561063/2097152:ℚ)]

private def mixed_01010100 : ℚ := (-970545/262144:ℚ)

private def form_01010100 : CornerBilinear := cornerBilinearOf 0 shift_01010100 mixed_01010100

private theorem check_01010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010100) (cross:=mixed_01010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010100) (ps:=profiles) box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt47 pt29 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw45,pw66,pw33] (by decide +kernel) (gx:=gap7Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01010101 : RayRectangle := box_0101010.half false true

private def box_010101010 : RayRectangle := box_01010101.half true false

private def box_0101010100 : RayRectangle := box_010101010.half false false

private def pw223 := cornerPower qLo qHi (178281/8388608:ℚ) (22336532322,22336532326) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (702569/8388608:ℚ) (196333284994,196333285002) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (8734615/8388608:ℚ) (10661595973773,10661595973781) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (7161751/8388608:ℚ) (7783224235658,7783224235674) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw17,pw85,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (785371/16777216:ℚ) (78084076820,78084076826) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (17040421/16777216:ℚ) (10249791213794,10249791213799) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (14943269/16777216:ℚ) (8323713990250,8323713990263) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw85,pw85,![pw227,pw227,pw228,pw229]⟩

private def gap18Cap : ℚ := 4*(pw141.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw141 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010100 : Fin 3 → ℚ := ![(16201421/16777216:ℚ), (364271/524288:ℚ), (-803989/1048576:ℚ)]

private def mixed_0101010100 : ℚ := (-33599/4096:ℚ)

private def form_0101010100 : CornerBilinear := cornerBilinearOf 0 shift_0101010100 mixed_0101010100

private theorem check_0101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010100) (cross:=mixed_0101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010100) (ps:=profiles) box_0101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt49 pt33 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw103,pw89,pw105] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_0101010101 : RayRectangle := box_010101010.half false true

private def box_01010101010 : RayRectangle := box_0101010101.half true false

private def box_010101010100 : RayRectangle := box_01010101010.half false false

private def pw230 := cornerPower qLo qHi (628445/33554432:ℚ) (18281205577,18281205581) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (1677021/33554432:ℚ) (86622106402,86622106408) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (33974563/33554432:ℚ) (10199176744366,10199176744370) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (30828835/33554432:ℚ) (8743490171394,8743490171405) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw85,pw141,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (136745/4194304:ℚ) (44010819994,44010819999) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (4188631/4194304:ℚ) (9978571094010,9978571094013) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (3926487/4194304:ℚ) (9007032411915,9007032411924) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw141,pw141,![pw234,pw234,pw235,pw236]⟩

private def gap19Cap : ℚ := 4*(pw171.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw171 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010100 : Fin 3 → ℚ := ![(15846607/16777216:ℚ), (11679/32768:ℚ), (-52289/262144:ℚ)]

private def mixed_010101010100 : ℚ := (-128091/16384:ℚ)

private def form_010101010100 : CornerBilinear := cornerBilinearOf 0 shift_010101010100 mixed_010101010100

private theorem check_010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010100) (cross:=mixed_010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010100) (ps:=profiles) box_010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt51 pt37 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw154,pw32,pw88] (by decide +kernel) (gx:=gap11Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_010101010101 : RayRectangle := box_01010101010.half false true

private def box_0101010101010 : RayRectangle := box_010101010101.half false false

private def box_01010101010100 : RayRectangle := box_0101010101010.half true false

private def pw237 := cornerPower qLo qHi (840377/33554432:ℚ) (28975971689,28975971693) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (1364665/33554432:ℚ) (62481992052,62481992057) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (33238343/33554432:ℚ) (9851105491066,9851105491070) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (31665479/33554432:ℚ) (9122550445921,9122550445930) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw141,pw171,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (542835/16777216:ℚ) (43483387502,43483387507) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (16496525/16777216:ℚ) (9736128650845,9736128650850) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (15972237/16777216:ℚ) (9250271351365,9250271351373) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw171,pw171,![pw241,pw241,pw242,pw243]⟩

private def gap20Cap : ℚ := 4*(pw188.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw188 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101010100 : Fin 3 → ℚ := ![(16163491/16777216:ℚ), (125937/131072:ℚ), (-227547/131072:ℚ)]

private def mixed_01010101010100 : ℚ := (-235023/4096:ℚ)

private def form_01010101010100 : CornerBilinear := cornerBilinearOf 0 shift_01010101010100 mixed_01010101010100

private theorem check_01010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010100) (cross:=mixed_01010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010100) (ps:=profiles) box_01010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt53 pt41 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw142,pw21,pw88] (by decide +kernel) (gx:=gap13Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_01010101010101 : RayRectangle := box_0101010101010.half true true

private def pt55 : CornerPoint qLo qHi := ⟨pw171,pw141,![pw238,pw237,pw239,pw240]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw189.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101010101 : Fin 3 → ℚ := ![(3937665/4194304:ℚ), (42263/262144:ℚ), (-42263/262144:ℚ)]

private def mixed_01010101010101 : ℚ := (-6353/1024:ℚ)

private def form_01010101010101 : CornerBilinear := cornerBilinearOf 0 shift_01010101010101 mixed_01010101010101

private theorem check_01010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010101) (cross:=mixed_01010101010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010101) (ps:=profiles) box_01010101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt52 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw142,pw21,pw88] (by decide +kernel) (gx:=gap13Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101010 :=
  adaptiveCornerCheck_split box_0101010101010 true check_01010101010100 check_01010101010101

private def box_0101010101011 : RayRectangle := box_010101010101.half false true

private def box_01010101010110 : RayRectangle := box_0101010101011.half true false

private def box_010101010101100 : RayRectangle := box_01010101010110.half false false

private def pw244 := cornerPower qLo qHi (609875/33554432:ℚ) (17432449145,17432449149) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (872019/33554432:ℚ) (30724122895,30724122899) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (32944557/33554432:ℚ) (9713457419595,9713457419600) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (32682413/33554432:ℚ) (9591239173292,9591239173298) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw188,pw47,![pw244,pw245,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (1118683/33554432:ℚ) (45597650527,45597650532) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (856539/33554432:ℚ) (29864165140,29864165144) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (32960037/33554432:ℚ) (9720692440564,9720692440569) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (32173605/33554432:ℚ) (9355654417008,9355654417015) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw188,pw171,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw253 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw253.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw253 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010101100 : Fin 3 → ℚ := ![(16160921/16777216:ℚ), (31163/32768:ℚ), (-273257/262144:ℚ)]

private def mixed_010101010101100 : ℚ := (-26593/2048:ℚ)

private def form_010101010101100 : CornerBilinear := cornerBilinearOf 0 shift_010101010101100 mixed_010101010101100

private theorem check_010101010101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010101100) (cross:=mixed_010101010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010101100) (ps:=profiles) box_010101010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt54 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw142,pw21,pw21] (by decide +kernel) (gx:=gap22Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_010101010101101 : RayRectangle := box_01010101010110.half false true

private def pw254 := cornerPower qLo qHi (1126863/33554432:ℚ) (46127234227,46127234232) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (602575/33554432:ℚ) (17102889672,17102889676) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (32951857/33554432:ℚ) (9716869035770,9716869035775) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (32427569/33554432:ℚ) (9472972785124,9472972785130) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw47,pw171,![pw254,pw255,pw256,pw257]⟩

private def gap23Cap : ℚ := 4*(pw252.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw252 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010101101 : Fin 3 → ℚ := ![(16084443/16777216:ℚ), (24087/65536:ℚ), (-85973/131072:ℚ)]

private def mixed_010101010101101 : ℚ := (37359/1024:ℚ)

private def form_010101010101101 : CornerBilinear := cornerBilinearOf 0 shift_010101010101101 mixed_010101010101101

private theorem check_010101010101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010101101) (cross:=mixed_010101010101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010101101) (ps:=profiles) box_010101010101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt42 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw172,pw21,pw21] (by decide +kernel) (gx:=gap23Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_01010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010110 :=
  adaptiveCornerCheck_split box_01010101010110 false check_010101010101100 check_010101010101101

private def box_01010101010111 : RayRectangle := box_0101010101011.half true true

private def pw258 := cornerPower qLo qHi (1639161/33554432:ℚ) (83543149545,83543149551) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (590585/33554432:ℚ) (16566655320,16566655324) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (32963847/33554432:ℚ) (9722473457962,9722473457966) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (31915271/33554432:ℚ) (9236871837600,9236871837608) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw47,pw141,![pw258,pw259,pw260,pw261]⟩

private def shift_01010101010111 : Fin 3 → ℚ := ![(16162651/16777216:ℚ), (227127/131072:ℚ), (-125077/131072:ℚ)]

private def mixed_01010101010111 : ℚ := (-233303/4096:ℚ)

private def form_01010101010111 : CornerBilinear := cornerBilinearOf 0 shift_01010101010111 mixed_01010101010111

private theorem check_01010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010111) (cross:=mixed_01010101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010111) (ps:=profiles) box_01010101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw142,pw21,pw88] (by decide +kernel) (gx:=gap14Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101011 :=
  adaptiveCornerCheck_split box_0101010101011 true check_01010101010110 check_01010101010111

private theorem check_010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010101 :=
  adaptiveCornerCheck_split box_010101010101 false check_0101010101010 check_0101010101011

private theorem check_01010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010 :=
  adaptiveCornerCheck_split box_01010101010 false check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half true true

private def box_010101010110 : RayRectangle := box_01010101011.half false false

private def pt60 : CornerPoint qLo qHi := ⟨pw141,pw85,![pw231,pw230,pw232,pw233]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw172.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw172 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010110 : Fin 3 → ℚ := ![(7720783/8388608:ℚ), (-300463/524288:ℚ), (300463/524288:ℚ)]

private def mixed_010101010110 : ℚ := (89809/4096:ℚ)

private def form_010101010110 : CornerBilinear := cornerBilinearOf 0 shift_010101010110 mixed_010101010110

private theorem check_010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110) (cross:=mixed_010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110) (ps:=profiles) box_010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt50 pt52 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw142,pw32,pw105] (by decide +kernel) (gx:=gap11Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_010101010111 : RayRectangle := box_01010101011.half false true

private def pt61 : CornerPoint qLo qHi := ⟨pw47,pw85,![pw160,pw159,pw161,pw162]⟩

private def shift_010101010111 : Fin 3 → ℚ := ![(15851807/16777216:ℚ), (54889/262144:ℚ), (-23683/65536:ℚ)]

private def mixed_010101010111 : ℚ := (-130691/16384:ℚ)

private def form_010101010111 : CornerBilinear := cornerBilinearOf 0 shift_010101010111 mixed_010101010111

private theorem check_010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010111) (cross:=mixed_010101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010111) (ps:=profiles) box_010101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt60 pt59 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw142,pw32,pw88] (by decide +kernel) (gx:=gap12Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_01010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011 :=
  adaptiveCornerCheck_split box_01010101011 false check_010101010110 check_010101010111

private theorem check_0101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101 :=
  adaptiveCornerCheck_split box_0101010101 true check_01010101010 check_01010101011

private theorem check_010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010 :=
  adaptiveCornerCheck_split box_010101010 false check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half true true

private def pt62 : CornerPoint qLo qHi := ⟨pw47,pw17,![pw144,pw143,pw145,pw146]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw142.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101011 : Fin 3 → ℚ := ![(16201421/16777216:ℚ), (82763/131072:ℚ), (-364271/524288:ℚ)]

private def mixed_010101011 : ℚ := (-866845/131072:ℚ)

private def form_010101011 : CornerBilinear := cornerBilinearOf 0 shift_010101011 mixed_010101011

private theorem check_010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101011) (cross:=mixed_010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101011) (ps:=profiles) box_010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt48 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw154,pw123,pw105] (by decide +kernel) (gx:=gap8Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_01010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_split box_01010101 true check_010101010 check_010101011

private theorem check_0101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 false check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half true true

private def pw262 := cornerPower qLo qHi (465201/2097152:ℚ) (919287875519,919287875537) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (59087/2097152:ℚ) (34921223297,34921223301) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (2156239/2097152:ℚ) (10450226977743,10450226977749) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (1631951/2097152:ℚ) (6719879040550,6719879040571) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw47,pw15,![pw262,pw263,pw264,pw265]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw103.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101011 : Fin 3 → ℚ := ![(7980185/8388608:ℚ), (1003555/2097152:ℚ), (-1216033/2097152:ℚ)]

private def mixed_0101011 : ℚ := (-1766297/524288:ℚ)

private def form_0101011 : CornerBilinear := cornerBilinearOf 0 shift_0101011 mixed_0101011

private theorem check_0101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101011) (cross:=mixed_0101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101011) (ps:=profiles) box_0101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt46 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw122,pw46,pw33] (by decide +kernel) (gx:=gap4Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 true check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 false check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half true true

private def pw266 := cornerPower qLo qHi (3169039/8388608:ℚ) (2137654836943,2137654836968) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (1025265/8388608:ℚ) (357405316508,357405316519) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (9413873/8388608:ℚ) (12005284081345,12005284081363) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (5219569/8388608:ℚ) (4714223238005,4714223238032) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw47,pw7,![pw266,pw267,pw268,pw269]⟩

private def gap27Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw45.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw270 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_01011 : Fin 3 → ℚ := ![(3641735/4194304:ℚ), (3594659/8388608:ℚ), (-259659/1048576:ℚ)]

private def mixed_01011 : ℚ := (-747811/524288:ℚ)

private def form_01011 : CornerBilinear := cornerBilinearOf 0 shift_01011 mixed_01011

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011) (cross:=mixed_01011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011) (ps:=profiles) box_01011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt44 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw45,pw270,pw215] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 true check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def pw271 := cornerPower qLo qHi (1948825/33554432:ℚ) (109906334774,109906334780) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (65160039/33554432:ℚ) (28630967911360,28630967911566) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw271,pw271,pw272,pw271]⟩

private def pw273 := cornerPower qLo qHi (728851/1048576:ℚ) (5618721237913,5618721237938) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (319725/1048576:ℚ) (1522086679211,1522086679233) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (1368301/1048576:ℚ) (15247291719123,15247291719169) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw273,pw274,pw275,pw274]⟩

private def gap29Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw276 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw277 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_011 : Fin 3 → ℚ := ![(1843517/2097152:ℚ), (8613075/16777216:ℚ), (-564617/2097152:ℚ)]

private def mixed_011 : ℚ := (-6605133/8388608:ℚ)

private def form_011 : CornerBilinear := cornerBilinearOf 0 shift_011 mixed_011

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011) (cross:=mixed_011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011) (ps:=profiles) box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt65 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw276,pw55,pw277,pw87] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw278 := cornerPower qLo qHi (2424299/33554432:ℚ) (155345369932,155345369940) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (14352917/33554432:ℚ) (2602857707218,2602857707244) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (52755947/33554432:ℚ) (20487042024656,20487042024758) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw278,pw279,pw278,pw280]⟩

private def pw281 := cornerPower qLo qHi (2196543/33554432:ℚ) (132858168410,132858168416) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (14580673/33554432:ℚ) (2668624348695,2668624348722) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (48135105/33554432:ℚ) (17716694400193,17716694400265) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw281,pw281,pw282,pw283]⟩

private def pw284 := cornerPower (2-qHi) (2-qLo) (32/51:ℚ) (8241153953705,8241153953749) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(3849971/4194304:ℚ), (2948555/8388608:ℚ), (914867/4194304:ℚ)]

private def mixed_1000 : ℚ := (121127/262144:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw37,pw37,pw284] (by decide +kernel) (gx:=gap15Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw285 := cornerPower qLo qHi (109277/8388608:ℚ) (10282300471,10282300474) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (1987875/8388608:ℚ) (1020755280931,1020755280950) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (4303581/8388608:ℚ) (3472025436661,3472025436689) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (10595037/8388608:ℚ) (14478885453905,14478885453944) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (2303643/33554432:ℚ) (143270936863,143270936870) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (22862181/33554432:ℚ) (5443699700426,5443699700451) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (39639397/33554432:ℚ) (13023120680895,13023120680921) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw289,pw289,pw290,pw291]⟩

private def pw292 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(2003343/2097152:ℚ), (-49809/2097152:ℚ), (1228297/4194304:ℚ)]

private def mixed_100100 : ℚ := (28157/131072:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 0 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt21 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw74,pw292,pw75] (by decide +kernel) (gx:=gap16Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw293 := cornerPower qLo qHi (43939/16777216:ℚ) (808785394,808785397) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (2053213/16777216:ℚ) (358146798633,358146798644) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (12626851/16777216:ℚ) (6373474559243,6373474559265) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (18918307/16777216:ℚ) (12096936610605,12096936610623) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (1073673/33554432:ℚ) (42724269827,42724269832) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (28286455/33554432:ℚ) (7628535331460,7628535331477) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (36675063/33554432:ℚ) (11513644084375,11513644084389) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw297,pw297,pw298,pw299]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(15855145/16777216:ℚ), (783999/2097152:ℚ), (528349/2097152:ℚ)]

private def mixed_10010100 : ℚ := (101813/65536:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 0 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt26 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw127,pw33,pw20] (by decide +kernel) (gx:=gap17Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw300 := cornerPower qLo qHi (199757/33554432:ℚ) (2972114578,2972114582) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (2296909/33554432:ℚ) (142607708019,142607708026) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (29160371/33554432:ℚ) (8005448797418,8005448797433) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (35451827/33554432:ℚ) (10910954402308,10910954402318) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw85,pw17,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower qLo qHi (478725/16777216:ℚ) (35629798682,35629798686) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (15249915/16777216:ℚ) (8596058944700,8596058944712) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (17347067/16777216:ℚ) (10543667931430,10543667931436) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw85,pw85,![pw304,pw304,pw305,pw306]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(2030179/2097152:ℚ), (-130783/1048576:ℚ), (228659/524288:ℚ)]

private def mixed_1001010100 : ℚ := (-166435/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 0 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt32 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw103,pw88,pw89] (by decide +kernel) (gx:=gap18Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw307 := cornerPower qLo qHi (350597/33554432:ℚ) (7249060020,7249060024) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (1399173/33554432:ℚ) (65004640450,65004640455) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (31106683/33554432:ℚ) (8868716561562,8868716561572) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (34252411/33554432:ℚ) (10331694448953,10331694448958) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw141,pw85,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (778485/33554432:ℚ) (25667251076,25667251080) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (31727371/33554432:ℚ) (9150827349817,9150827349826) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (33824523/33554432:ℚ) (10127879028862,10127879028866) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw141,pw141,![pw311,pw311,pw312,pw313]⟩

private def shift_100101010100 : Fin 3 → ℚ := ![(4076579/4194304:ℚ), (-211185/524288:ℚ), (261101/524288:ℚ)]

private def mixed_100101010100 : ℚ := (-164701/16384:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 0 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt35 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw142,pw88,pw32] (by decide +kernel) (gx:=gap19Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def pw314 := cornerPower qLo qHi (1237009/33554432:ℚ) (53475044489,53475044493) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (188433/33554432:ℚ) (2709533986,2709533989) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (32317423/33554432:ℚ) (9422024714119,9422024714126) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (33365999/33554432:ℚ) (9911138919132,9911138919135) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw141,pw47,![pw314,pw315,pw316,pw317]⟩

private def shift_100101010101 : Fin 3 → ℚ := ![(16084443/16777216:ℚ), (-4987/131072:ℚ), (9807/131072:ℚ)]

private def mixed_100101010101 : ℚ := (3317/2048:ℚ)

private def form_100101010101 : CornerBilinear := cornerBilinearOf 0 shift_100101010101 mixed_100101010101

private theorem check_100101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101) (cross:=mixed_100101010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101) (ps:=profiles) box_100101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt42 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw142,pw21,pw32] (by decide +kernel) (gx:=gap19Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pt78 : CornerPoint qLo qHi := ⟨pw85,pw47,![pw156,pw155,pw157,pw158]⟩

private def shift_10010101011 : Fin 3 → ℚ := ![(4086219/4194304:ℚ), (-280381/524288:ℚ), (89995/262144:ℚ)]

private def mixed_10010101011 : ℚ := (-24727/4096:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 0 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt74 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw142,pw88,pw89] (by decide +kernel) (gx:=gap24Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def pt79 : CornerPoint qLo qHi := ⟨pw17,pw47,![pw129,pw128,pw130,pw131]⟩

private def shift_100101011 : Fin 3 → ℚ := ![(2030179/2097152:ℚ), (-228659/524288:ℚ), (887209/2097152:ℚ)]

private def mixed_100101011 : ℚ := (-315989/65536:ℚ)

private def form_100101011 : CornerBilinear := cornerBilinearOf 0 shift_100101011 mixed_100101011

private theorem check_100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011) (cross:=mixed_100101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011) (ps:=profiles) box_100101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt78 pt72 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw154,pw88,pw123] (by decide +kernel) (gx:=gap25Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_10010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def pt80 : CornerPoint qLo qHi := ⟨pw15,pw47,![pw107,pw106,pw108,pw109]⟩

private def pw318 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_1001011 : Fin 3 → ℚ := ![(15855145/16777216:ℚ), (-528349/2097152:ℚ), (396417/2097152:ℚ)]

private def mixed_1001011 : ℚ := (-58495/131072:ℚ)

private def form_1001011 : CornerBilinear := cornerBilinearOf 0 shift_1001011 mixed_1001011

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011) (cross:=mixed_1001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011) (ps:=profiles) box_1001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt79 pt70 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw103,pw33,pw318] (by decide +kernel) (gx:=gap26Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def pw319 := cornerPower qLo qHi (5994221/16777216:ℚ) (1956780612197,1956780612221) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (2394387/16777216:ℚ) (456955290449,456955290462) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (10782995/16777216:ℚ) (4962701104677,4962701104703) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (19171603/16777216:ℚ) (12354648655751,12354648655772) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw7,pw47,![pw319,pw320,pw321,pw322]⟩

private def pw323 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_10011 : Fin 3 → ℚ := ![(2052439/2097152:ℚ), (-1621065/4194304:ℚ), (4960145/8388608:ℚ)]

private def mixed_10011 : ℚ := (-1590859/1048576:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 0 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt80 pt68 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw45,pw292,pw323] (by decide +kernel) (gx:=gap28Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def pw324 := cornerPower qLo qHi (630659/16777216:ℚ) (55150167547,55150167552) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (32923773/16777216:ℚ) (29111239648368,29111239648580) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw324,pw324,pw324,pw325]⟩

private def pw326 := cornerPower qLo qHi (10758689/16777216:ℚ) (4944982696860,4944982696886) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (6018527/16777216:ℚ) (1969371499706,1969371499731) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (22795743/16777216:ℚ) (16255943066224,16255943066280) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw326,pw327,pw327,pw328]⟩

private def shift_101 : Fin 3 → ℚ := ![(7158855/8388608:ℚ), (-142541/1048576:ℚ), (4103897/8388608:ℚ)]

private def mixed_101 : ℚ := (-5843319/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw214,pw37,pw277] (by decide +kernel) (gx:=gap30Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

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

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def pw329 := cornerPower qLo qHi (962365/33554432:ℚ) (35920127998,35920128002) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (438077/33554432:ℚ) (10318451920,10318451924) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (32592067/33554432:ℚ) (9549250020312,9549250020318) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (33116355/33554432:ℚ) (9793863460319,9793863460323) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw171,pw47,![pw329,pw330,pw331,pw332]⟩

private def pt85 : CornerPoint qLo qHi := ⟨pw171,pw171,![pw191,pw190,pw192,pw192]⟩

private def shift_11000000000000 : Fin 3 → ℚ := ![(16084443/16777216:ℚ), (-931/32768:ℚ), (-85973/131072:ℚ)]

private def mixed_11000000000000 : ℚ := (82479/2048:ℚ)

private def form_11000000000000 : CornerBilinear := cornerBilinearOf 0 shift_11000000000000 mixed_11000000000000

private theorem check_11000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000) (cross:=mixed_11000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000) (ps:=profiles) box_11000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt58 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw172,pw21,pw21] (by decide +kernel) (gx:=gap20Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def pw333 := cornerPower qLo qHi (834051/16777216:ℚ) (85893070668,85893070674) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (47619/16777216:ℚ) (918747567,918747570) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (16467453/16777216:ℚ) (9708947754801,9708947754805) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (16205309/16777216:ℚ) (9465125493293,9465125493300) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw171,pw141,![pw333,pw334,pw335,pw336]⟩

private def shift_11000000000001 : Fin 3 → ℚ := ![(16162651/16777216:ℚ), (81817/262144:ℚ), (-125077/131072:ℚ)]

private def mixed_11000000000001 : ℚ := (75693/4096:ℚ)

private def form_11000000000001 : CornerBilinear := cornerBilinearOf 0 shift_11000000000001 mixed_11000000000001

private theorem check_11000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001) (cross:=mixed_11000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001) (ps:=profiles) box_11000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw172,pw21,pw21] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1100000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def pt87 : CornerPoint qLo qHi := ⟨pw141,pw141,![pw174,pw173,pw175,pw175]⟩

private def shift_1100000000001 : Fin 3 → ℚ := ![(16089495/16777216:ℚ), (-3125/65536:ℚ), (-82447/524288:ℚ)]

private def mixed_1100000000001 : ℚ := (-49501/4096:ℚ)

private def form_1100000000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000000001 mixed_1100000000001

private theorem check_1100000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001) (cross:=mixed_1100000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001) (ps:=profiles) box_1100000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt86 pt77 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw172,pw21,pw21] (by decide +kernel) (gx:=gap21Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_110000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def pt88 : CornerPoint qLo qHi := ⟨pw141,pw85,![pw164,pw163,pw165,pw166]⟩

private def shift_110000000001 : Fin 3 → ℚ := ![(15851807/16777216:ℚ), (198187/524288:ℚ), (-23683/65536:ℚ)]

private def mixed_110000000001 : ℚ := (-38243/8192:ℚ)

private def form_110000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000001 mixed_110000000001

private theorem check_110000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001) (cross:=mixed_110000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001) (ps:=profiles) box_110000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw172,pw21,pw21] (by decide +kernel) (gx:=gap19Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def pt89 : CornerPoint qLo qHi := ⟨pw85,pw85,![pw152,pw151,pw153,pw153]⟩

private def shift_11000000001 : Fin 3 → ℚ := ![(4086219/4194304:ℚ), (-280381/524288:ℚ), (-634843/1048576:ℚ)]

private def mixed_11000000001 : ℚ := (44221/16384:ℚ)

private def form_11000000001 : CornerBilinear := cornerBilinearOf 0 shift_11000000001 mixed_11000000001

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001) (cross:=mixed_11000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001) (ps:=profiles) box_11000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt88 pt78 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw172,pw21,pw32] (by decide +kernel) (gx:=gap24Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def pt90 : CornerPoint qLo qHi := ⟨pw85,pw17,![pw138,pw137,pw139,pw140]⟩

private def shift_1100000001 : Fin 3 → ℚ := ![(16201421/16777216:ℚ), (-570183/1048576:ℚ), (-364271/524288:ℚ)]

private def mixed_1100000001 : ℚ := (423459/65536:ℚ)

private def form_1100000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000001 mixed_1100000001

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001) (cross:=mixed_1100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001) (ps:=profiles) box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw142,pw32,pw88] (by decide +kernel) (gx:=gap18Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def pt91 : CornerPoint qLo qHi := ⟨pw17,pw85,![pw148,pw147,pw149,pw150]⟩

private def shift_1100000010 : Fin 3 → ℚ := ![(2030179/2097152:ℚ), (-228659/524288:ℚ), (-617781/1048576:ℚ)]

private def mixed_1100000010 : ℚ := (79911/32768:ℚ)

private def form_1100000010 : CornerBilinear := cornerBilinearOf 0 shift_1100000010 mixed_1100000010

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010) (cross:=mixed_1100000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010) (ps:=profiles) box_1100000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt89 pt79 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw142,pw88,pw32] (by decide +kernel) (gx:=gap25Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pt92 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw125,pw124,pw126,pw126]⟩

private def shift_1100000011 : Fin 3 → ℚ := ![(15999685/16777216:ℚ), (-368447/1048576:ℚ), (-188017/524288:ℚ)]

private def mixed_1100000011 : ℚ := (70951/65536:ℚ)

private def form_1100000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000011 mixed_1100000011

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011) (cross:=mixed_1100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011) (ps:=profiles) box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt90 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw154,pw21,pw21] (by decide +kernel) (gx:=gap25Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def pw337 := cornerPower qLo qHi (4373957/16777216:ℚ) (1187481782799,1187481782819) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (868923/16777216:ℚ) (91654233238,91654233243) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (16597563/16777216:ℚ) (9830812129472,9830812129476) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (13451835/16777216:ℚ) (7045978119408,7045978119427) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw85,pw15,![pw337,pw338,pw339,pw340]⟩

private def shift_110000010 : Fin 3 → ℚ := ![(7980185/8388608:ℚ), (101199/131072:ℚ), (-1216033/2097152:ℚ)]

private def mixed_110000010 : ℚ := (-532857/131072:ℚ)

private def form_110000010 : CornerBilinear := cornerBilinearOf 0 shift_110000010 mixed_110000010

private theorem check_110000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000010) (cross:=mixed_110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000010) (ps:=profiles) box_110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt90 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw142,pw32,pw105] (by decide +kernel) (gx:=gap18Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw341 := cornerPower qLo qHi (4478187/16777216:ℚ) (1232643533209,1232643533229) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (1813269/16777216:ℚ) (294115453736,294115453746) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (16493333/16777216:ℚ) (9733142916740,9733142916745) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (14396181/16777216:ℚ) (7845911867538,7845911867553) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw341,pw342,pw343,pw344]⟩

private def shift_110000011 : Fin 3 → ℚ := ![(282237/262144:ℚ), (-646603/524288:ℚ), (-2815551/2097152:ℚ)]

private def mixed_110000011 : ℚ := (1066661/131072:ℚ)

private def form_110000011 : CornerBilinear := cornerBilinearOf 0 shift_110000011 mixed_110000011

private theorem check_110000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000011) (cross:=mixed_110000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000011) (ps:=profiles) box_110000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt93 pt92 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw103,pw21,pw88] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def pt95 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw100,pw99,pw101,pw102]⟩

private def shift_11000010 : Fin 3 → ℚ := ![(15855145/16777216:ℚ), (-528349/2097152:ℚ), (-21637/65536:ℚ)]

private def mixed_11000010 : ℚ := (160115/262144:ℚ)

private def form_11000010 : CornerBilinear := cornerBilinearOf 0 shift_11000010 mixed_11000010

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010) (cross:=mixed_11000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010) (ps:=profiles) box_11000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt92 pt80 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw103,pw88,pw123] (by decide +kernel) (gx:=gap26Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pt96 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw91,pw90,pw92,pw92]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(16231015/16777216:ℚ), (-754259/2097152:ℚ), (-534127/1048576:ℚ)]

private def mixed_11000011 : ℚ := (386025/262144:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 0 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt94 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw127,pw21,pw21] (by decide +kernel) (gx:=gap26Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def pw345 := cornerPower qLo qHi (14937961/33554432:ℚ) (2773009423477,2773009423504) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (6033559/33554432:ℚ) (659057739089,659057739104) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (35393687/33554432:ℚ) (10882607231081,10882607231090) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (22810775/33554432:ℚ) (5424312124666,5424312124691) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw345,pw346,pw347,pw348]⟩

private def shift_1100010 : Fin 3 → ℚ := ![(3641735/4194304:ℚ), (1332641/2097152:ℚ), (-259659/1048576:ℚ)]

private def mixed_1100010 : ℚ := (-748647/524288:ℚ)

private def form_1100010 : CornerBilinear := cornerBilinearOf 0 shift_1100010 mixed_1100010

private theorem check_1100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100010) (cross:=mixed_1100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100010) (ps:=profiles) box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt64 pt94 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw127,pw66,pw19] (by decide +kernel) (gx:=gap17Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw349 := cornerPower qLo qHi (267359/524288:ℚ) (3439045479176,3439045479204) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (125857/524288:ℚ) (1041862864709,1041862864728) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (519073/524288:ℚ) (9842805871581,9842805871585) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (388001/524288:ℚ) (6205640921732,6205640921755) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw349,pw350,pw351,pw352]⟩

private def shift_1100011 : Fin 3 → ℚ := ![(1973517/2097152:ℚ), (111445/2097152:ℚ), (-1693629/4194304:ℚ)]

private def mixed_1100011 : ℚ := (-46827/262144:ℚ)

private def form_1100011 : CornerBilinear := cornerBilinearOf 0 shift_1100011 mixed_1100011

private theorem check_1100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100011) (cross:=mixed_1100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100011) (ps:=profiles) box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt97 pt96 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw45,pw89,pw105] (by decide +kernel) (gx:=gap26Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pt99 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw96,pw95,pw97,pw98]⟩

private def shift_1100100 : Fin 3 → ℚ := ![(2052439/2097152:ℚ), (-1621065/4194304:ℚ), (-182609/262144:ℚ)]

private def mixed_1100100 : ℚ := (544359/262144:ℚ)

private def form_1100100 : CornerBilinear := cornerBilinearOf 0 shift_1100100 mixed_1100100

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100) (cross:=mixed_1100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100) (ps:=profiles) box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt95 pt81 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw45,pw19,pw20] (by decide +kernel) (gx:=gap28Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pt100 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw42,pw41,pw43,pw44]⟩

private def shift_1100101 : Fin 3 → ℚ := ![(15324339/16777216:ℚ), (-300921/2097152:ℚ), (-365699/2097152:ℚ)]

private def mixed_1100101 : ℚ := (69495/524288:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 0 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt96 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw104,pw105,pw66] (by decide +kernel) (gx:=gap28Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half false false

private def pt101 : CornerPoint qLo qHi := ⟨pw76,pw15,![pw82,pw81,pw83,pw84]⟩

private def pw353 := cornerPower qLo qHi (18092513/33554432:ℚ) (3756922419730,3756922419758) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (11267615/33554432:ℚ) (1773609115805,1773609115829) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (32239135/33554432:ℚ) (9385874257731,9385874257738) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (28044831/33554432:ℚ) (7525512372830,7525512372847) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw76,pw7,![pw353,pw354,pw355,pw356]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw45.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100110 : Fin 3 → ℚ := ![(4809159/4194304:ℚ), (-1612805/2097152:ℚ), (-4609357/4194304:ℚ)]

private def mixed_1100110 : ℚ := (682105/262144:ℚ)

private def form_1100110 : CornerBilinear := cornerBilinearOf 0 shift_1100110 mixed_1100110

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110) (cross:=mixed_1100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110) (ps:=profiles) box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt98 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw93,pw21,pw21] (by decide +kernel) (gx:=gap31Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1100111 : RayRectangle := box_110011.half false true

private def pt103 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw35,pw34,pw36,pw36]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw74.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100111 : Fin 3 → ℚ := ![(15442377/16777216:ℚ), (-87013/524288:ℚ), (-28691/131072:ℚ)]

private def mixed_1100111 : ℚ := (133795/524288:ℚ)

private def form_1100111 : CornerBilinear := cornerBilinearOf 0 shift_1100111 mixed_1100111

private theorem check_1100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100111) (cross:=mixed_1100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100111) (ps:=profiles) box_1100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt102 pt100 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw86,pw88,pw89] (by decide +kernel) (gx:=gap32Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 false check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def pw357 := cornerPower qLo qHi (6777937/8388608:ℚ) (7132545680747,7132545680767) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (3707823/8388608:ℚ) (2741690390449,2741690390476) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (9999279/8388608:ℚ) (13209884346704,13209884346732) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw357,pw358,pw359,pw358]⟩

private def pw360 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(1843517/2097152:ℚ), (-221705/1048576:ℚ), (-564617/2097152:ℚ)]

private def mixed_11010 : ℚ := (20197/65536:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt66 pt98 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw55,pw360,pw18] (by decide +kernel) (gx:=gap16Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half false true

private def pw361 := cornerPower qLo qHi (1899999/2097152:ℚ) (8551499947245,8551499947257) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (1245729/2097152:ℚ) (4379973096086,4379973096114) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (2294305/2097152:ℚ) (11530475207389,11530475207403) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw361,pw362,pw363,pw362]⟩

private def shift_11011 : Fin 3 → ℚ := ![(6348539/8388608:ℚ), (582119/2097152:ℚ), (-1483079/8388608:ℚ)]

private def mixed_11011 : ℚ := (-129085/2097152:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 0 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt104 pt103 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw87,pw46,pw33] (by decide +kernel) (gx:=gap28Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def pw364 := cornerPower qLo qHi (25823749/33554432:ℚ) (6602999496989,6602999497010) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (16119291/33554432:ℚ) (3128539695187,3128539695215) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (41285115/33554432:ℚ) (13890431612471,13890431612504) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw364,pw365,pw365,pw366]⟩

private def shift_11100 : Fin 3 → ℚ := ![(7158855/8388608:ℚ), (-142541/1048576:ℚ), (1091777/4194304:ℚ)]

private def mixed_11100 : ℚ := (-300961/1048576:ℚ)

private def form_11100 : CornerBilinear := cornerBilinearOf 0 shift_11100 mixed_11100

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100) (cross:=mixed_11100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100) (ps:=profiles) box_11100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt100 pt83 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw215,pw16,pw56,pw57] (by decide +kernel) (gx:=gap30Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11101 : RayRectangle := box_1110.half true true

private def pw367 := cornerPower qLo qHi (15008019/16777216:ℚ) (8380951406223,8380951406236) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (10157805/16777216:ℚ) (4514450889903,4514450889930) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (18546413/16777216:ℚ) (11722205102238,11722205102254) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw367,pw368,pw368,pw369]⟩

private def pw370 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_11101 : Fin 3 → ℚ := ![(8088683/8388608:ℚ), (-2127197/8388608:ℚ), (-767879/4194304:ℚ)]

private def mixed_11101 : ℚ := (384947/2097152:ℚ)

private def form_11101 : CornerBilinear := cornerBilinearOf 0 shift_11101 mixed_11101

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101) (cross:=mixed_11101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101) (ps:=profiles) box_11101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt103 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw87,pw33,pw370] (by decide +kernel) (gx:=gap30Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw371 := cornerPower qLo qHi (6465435/8388608:ℚ) (6618402609322,6618402609344) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (4020325/8388608:ℚ) (3116860958314,3116860958342) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (8214629/8388608:ℚ) (9673279946601,9673279946606) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (6117477/8388608:ℚ) (6062808028233,6062808028257) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw371,pw372,pw373,pw374]⟩

private def pw375 := cornerPower qLo qHi (17056431/16777216:ℚ) (10265058587366,10265058587371) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (12303697/16777216:ℚ) (6116887382650,6116887382673) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (16498001/16777216:ℚ) (9737509386527,9737509386531) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw375,pw376,pw376,pw377]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11110 : Fin 3 → ℚ := ![(5106451/4194304:ℚ), (-4346881/8388608:ℚ), (-1446049/2097152:ℚ)]

private def mixed_11110 : ℚ := (1494789/2097152:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 0 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt108 pt107 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw18,pw21,pw66] (by decide +kernel) (gx:=gap30Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def pt110 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw2,pw1,pw1,pw1]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111 : Fin 3 → ℚ := ![(14360803/16777216:ℚ), (-1441987/8388608:ℚ), (-870431/4194304:ℚ)]

private def mixed_11111 : ℚ := (526491/2097152:ℚ)

private def form_11111 : CornerBilinear := cornerBilinearOf 0 shift_11111 mixed_11111

private theorem check_11111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111) (cross:=mixed_11111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111) (ps:=profiles) box_11111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt105 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw19,pw66,pw21] (by decide +kernel) (gx:=gap30Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_1111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 12 → Fin 4 → ℚ := ![![(11/25:ℚ), (57/160:ℚ), (91/800:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (19/50:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (333/800:ℚ), (91/800:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (3/50:ℚ), (3/50:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)], ![(363/800:ℚ), (137/400:ℚ), (91/800:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (43/400:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (91/800:ℚ), (67/800:ℚ)], ![(23/50:ℚ), (9/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (317/800:ℚ), (91/800:ℚ), (3/100:ℚ)], ![(23/50:ℚ), (23/50:ℚ), (1/25:ℚ), (1/25:ℚ)], ![(23/50:ℚ), (23/50:ℚ), (1/20:ℚ), (3/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(100331627/500000000:ℚ), (200392243/500000000:ℚ), (19927613/50000000:ℚ)], ![(89121439/500000000:ℚ), (41234373/100000000:ℚ), (25588337/62500000:ℚ)], ![(142694239/1000000000:ℚ), (104800669/250000000:ℚ), (87620617/200000000:ℚ)], ![(23640981/200000000:ℚ), (223503357/500000000:ℚ), (434788381/1000000000:ℚ)], ![(118357943/1000000000:ℚ), (440365933/1000000000:ℚ), (110319031/250000000:ℚ)], ![(40043803/200000000:ℚ), (401207153/1000000000:ℚ), (49821729/125000000:ℚ)], ![(38871747/200000000:ℚ), (161609/400000:ℚ), (80323753/200000000:ℚ)], ![(12137367/62500000:ℚ), (201888899/500000000:ℚ), (40202433/100000000:ℚ)], ![(89430953/500000000:ℚ), (204875427/500000000:ℚ), (10284681/25000000:ℚ)], ![(28605757/200000000:ℚ), (409323251/1000000000:ℚ), (111911991/250000000:ℚ)], ![(39795629/500000000:ℚ), (230755607/500000000:ℚ), (57362191/125000000:ℚ)], ![(39795629/500000000:ℚ), (115104809/250000000:ℚ), (229994753/500000000:ℚ)]]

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


end HlawkaSeamLowStrip0110Chart0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamLowStrip110Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(19/40:ℚ), (87/400:ℚ), (87/400:ℚ), (9/100:ℚ)],![(298887871/1000000000:ℚ), (60134169/200000000:ℚ), (100110321/250000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (99/400:ℚ), (99/400:ℚ), (3/100:ℚ)],![(273572201/1000000000:ℚ), (270607699/1000000000:ℚ), (4558201/10000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (27/80:ℚ), (39/400:ℚ), (9/100:ℚ)],![(179692549/1000000000:ℚ), (26306309/62500000:ℚ), (399406507/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (27/80:ℚ), (63/400:ℚ), (3/100:ℚ)],![(182946937/1000000000:ℚ), (361546189/1000000000:ℚ), (227753437/500000000:ℚ)]⟩,
  ⟨![(193/400:ℚ), (27/80:ℚ), (9/100:ℚ), (9/100:ℚ)],![(175301353/1000000000:ℚ), (210945103/500000000:ℚ), (402808441/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)],![(294235591/1000000000:ℚ), (293917211/1000000000:ℚ), (205923599/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)],![(13254459/50000000:ℚ), (265114047/1000000000:ℚ), (469796773/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)],![(44175909/250000000:ℚ), (82378231/200000000:ℚ), (411405209/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (69/800:ℚ), (69/800:ℚ)],![(84668467/500000000:ℚ), (10384459/25000000:ℚ), (207642353/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (57/400:ℚ), (3/100:ℚ)],![(21157651/125000000:ℚ), (360768399/1000000000:ℚ), (469970393/1000000000:ℚ)]⟩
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

private def box_00 : RayRectangle := box_0.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (630659/16777216:ℚ) (55150167547,55150167552) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (32923773/16777216:ℚ) (29111239648368,29111239648580) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (5736883/33554432:ℚ) (608438427378,608438427392) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (27817549/33554432:ℚ) (7429077197618,7429077197636) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (39291315/33554432:ℚ) (12842332360799,12842332360824) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (205537/4194304:ℚ) (83958338930,83958338936) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3988767/4194304:ℚ) (9234516433740,9234516433748) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4399841/4194304:ℚ) (10787750391816,10787750391825) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (13088701/33554432:ℚ) (2248965431960,2248965431985) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (20465731/33554432:ℚ) (4567438235880,4567438235907) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw10]⟩

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_00 : Fin 3 → ℚ := ![(4712699/8388608:ℚ), (5332811/16777216:ℚ), (3688515/16777216:ℚ)]

private def mixed_00 : ℚ := (-1111551/4194304:ℚ)

private def form_00 : CornerBilinear := cornerBilinearOf 2 shift_00 mixed_00

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00) (cross:=mixed_00)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00) (ps:=profiles) box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half false false

private def pw17 := cornerPower qLo qHi (2891809/16777216:ℚ) (616313131978,616313131993) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (22274015/16777216:ℚ) (15670216056244,15670216056294) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (11280417/16777216:ℚ) (5330412262202,5330412262227) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw17,pw17,pw18,pw19]⟩

private def pw20 := cornerPower qLo qHi (18335485/33554432:ℚ) (3837202521754,3837202521782) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (15218947/33554432:ℚ) (2856136083971,2856136083998) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (31996163/33554432:ℚ) (9274005917262,9274005917270) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (1558269/33554432:ℚ) (77103601690,77103601696) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw20,pw21,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw24.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw24 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw25 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(49091/131072:ℚ), (5332811/16777216:ℚ), (3688515/16777216:ℚ)]

private def mixed_010 : ℚ := (-553731/4194304:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 2 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw25,pw26,pw27,pw28] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half false true

private def pw29 := cornerPower qLo qHi (4362071/16777216:ℚ) (1182371302500,1182371302520) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (29192361/16777216:ℚ) (24058118503836,24058118503981) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw29,pw29,pw30,pw29]⟩

private def pw31 := cornerPower qLo qHi (25344587/33554432:ℚ) (6409867661781,6409867661803) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (8209845/33554432:ℚ) (1073816956510,1073816956529) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (41764277/33554432:ℚ) (14146816844918,14146816844954) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw31,pw32,pw33,pw32]⟩

private def pw34 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw34.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw35 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_011 : Fin 3 → ℚ := ![(689753/4194304:ℚ), (8293927/16777216:ℚ), (5450833/16777216:ℚ)]

private def mixed_011 : ℚ := (-2034289/4194304:ℚ)

private def form_011 : CornerBilinear := cornerBilinearOf 2 shift_011 mixed_011

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011) (cross:=mixed_011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011) (ps:=profiles) box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw36,pw37,pw38] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half false false

private def pw39 := cornerPower qLo qHi (10638561/33554432:ℚ) (1619252240400,1619252240423) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (39693087/33554432:ℚ) (13051089388749,13051089388775) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (27415777/33554432:ℚ) (7259732160228,7259732160246) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw39,pw40,pw39,pw41]⟩

private def pw42 := cornerPower qLo qHi (9992543/33554432:ℚ) (1466198092267,1466198092289) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (23561889/33554432:ℚ) (5710119497730,5710119497754) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (6784673/33554432:ℚ) (793753757478,793753757494) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (26769759/33554432:ℚ) (6990473150619,6990473150639) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (60509/131072:ℚ) (2937270992427,2937270992454) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (136099/131072:ℚ) (10614663344654,10614663344661) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (5027/131072:ℚ) (56934361747,56934361752) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw46,pw47,pw48,pw46]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw34.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(1033237/2097152:ℚ), (573691/2097152:ℚ), (2529013/16777216:ℚ)]

private def mixed_1000 : ℚ := (-596083/4194304:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 2 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw49,pw50,pw49] (by decide +kernel) (gx:=gap3Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def pw51 := cornerPower qLo qHi (5018615/8388608:ℚ) (4429812300079,4429812300107) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (7564297/8388608:ℚ) (8487921997388,8487921997401) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (3369993/8388608:ℚ) (2356450509756,2356450509782) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (824311/8388608:ℚ) (252926118002,252926118012) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw24.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw24 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_1001 : Fin 3 → ℚ := ![(2646225/4194304:ℚ), (1402849/8388608:ℚ), (3688515/16777216:ℚ)]

private def mixed_1001 : ℚ := (-743999/2097152:ℚ)

private def form_1001 : CornerBilinear := cornerBilinearOf 2 shift_1001 mixed_1001

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001) (cross:=mixed_1001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001) (ps:=profiles) box_1001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw28,pw26,pw55] (by decide +kernel) (gx:=gap4Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half false false

private def box_10100 : RayRectangle := box_1010.half true false

private def pw56 := cornerPower qLo qHi (8247133/16777216:ℚ) (3244671863884,3244671863911) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (12724387/16777216:ℚ) (6451681297148,6451681297170) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (8530083/16777216:ℚ) (3422873848397,3422873848424) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (4052829/16777216:ℚ) (1052298555978,1052298555997) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (699747/1048576:ℚ) (5267290622387,5267290622413) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (610973/1048576:ℚ) (4248179248172,4248179248200) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (873117/1048576:ℚ) (7480867174636,7480867174654) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (86685/1048576:ℚ) (192322857303,192322857311) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw24,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap5Cap : ℚ := 4*(pw64.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10100 : Fin 3 → ℚ := ![(49091/131072:ℚ), (788739/4194304:ℚ), (3688515/16777216:ℚ)]

private def mixed_10100 : ℚ := (-325427/1048576:ℚ)

private def form_10100 : CornerBilinear := cornerBilinearOf 2 shift_10100 mixed_10100

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100) (cross:=mixed_10100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100) (ps:=profiles) box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt12 pt5 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw35,pw15,pw13] (by decide +kernel) (gx:=gap1Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10101 : RayRectangle := box_1010.half true true

private def pw65 := cornerPower qLo qHi (6366335/8388608:ℚ) (6458339014603,6458339014625) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (6216577/8388608:ℚ) (6219210064199,6219210064222) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (2022273/8388608:ℚ) (1048891905385,1048891905404) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw65,pw66,pw66,pw67]⟩

private def pw68 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw68.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_10101 : Fin 3 → ℚ := ![(496053/2097152:ℚ), (307055/2097152:ℚ), (482893/2097152:ℚ)]

private def mixed_10101 : ℚ := (253379/1048576:ℚ)

private def form_10101 : CornerBilinear := cornerBilinearOf 2 shift_10101 mixed_10101

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101) (cross:=mixed_10101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101) (ps:=profiles) box_10101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt11 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw69,pw14,pw68] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half true false

private def pw70 := cornerPower qLo qHi (28472431/33554432:ℚ) (7708182825778,7708182825795) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (13470609/33554432:ℚ) (2353856837466,2353856837492) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (38636433/33554432:ℚ) (12504732594013,12504732594035) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw70,pw71,pw72,pw71]⟩

private def pw73 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(689753/4194304:ℚ), (-395345/2097152:ℚ), (5450833/16777216:ℚ)]

private def mixed_10110 : ℚ := (928575/2097152:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt13 pt7 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw74,pw75,pw13] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half true true

private def pw76 := cornerPower qLo qHi (31310251/33554432:ℚ) (8960881405437,8960881405447) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (19021397/33554432:ℚ) (4067193973821,4067193973849) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (35798613/33554432:ℚ) (11080600450638,11080600450648) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw76,pw77,pw78,pw77]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(2072465/8388608:ℚ), (221313/1048576:ℚ), (3774891/16777216:ℚ)]

private def mixed_10111 : ℚ := (7363/65536:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 2 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw80,pw81,pw74] (by decide +kernel) (gx:=gap2Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def pw82 := cornerPower qLo qHi (16102345/33554432:ℚ) (3123328367888,3123328367915) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (51006519/33554432:ℚ) (19420764112612,19420764112701) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw82,pw83,pw82,pw82]⟩

private def pw84 := cornerPower qLo qHi (14170995/16777216:ℚ) (7652287192991,7652287193008) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (19383437/16777216:ℚ) (12571711635499,12571711635522) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (2606221/16777216:ℚ) (522669437662,522669437676) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw84,pw85,pw86,pw86]⟩

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_110 : Fin 3 → ℚ := ![(10145063/16777216:ℚ), (60539/4194304:ℚ), (2485143/8388608:ℚ)]

private def mixed_110 : ℚ := (-1401873/4194304:ℚ)

private def form_110 : CornerBilinear := cornerBilinearOf 2 shift_110 mixed_110

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110) (cross:=mixed_110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110) (ps:=profiles) box_110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt17 pt11 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw87,pw34,pw14] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def pw88 := cornerPower qLo qHi (11637395/16777216:ℚ) (5600235966584,5600235966609) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (13528429/16777216:ℚ) (7109671689637,7109671689656) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (9334125/16777216:ℚ) (3948164051303,3948164051330) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (945517/16777216:ℚ) (104785625456,104785625462) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw24,pw12,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (30802267/33554432:ℚ) (8731550398316,8731550398327) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (36306597/33554432:ℚ) (11330843109369,11330843109381) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (11140773/33554432:ℚ) (1742068261109,1742068261132) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw92,pw93,pw94,pw94]⟩

private def shift_11100 : Fin 3 → ℚ := ![(253921/4194304:ℚ), (60539/4194304:ℚ), (2485143/8388608:ℚ)]

private def mixed_11100 : ℚ := (740053/2097152:ℚ)

private def form_11100 : CornerBilinear := cornerBilinearOf 2 shift_11100 mixed_11100

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100) (cross:=mixed_11100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100) (ps:=profiles) box_11100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw81,pw25,pw50] (by decide +kernel) (gx:=gap5Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw95 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (27177755/33554432:ℚ) (7160088289213,7160088289232) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (31542501/33554432:ℚ) (9066460790939,9066460790948) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (14765285/33554432:ℚ) (2722375939163,2722375939190) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (6376677/33554432:ℚ) (719441720279,719441720295) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw24,pw95,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (7309107/8388608:ℚ) (8038568153260,8038568153275) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (7370957/8388608:ℚ) (8146648161457,8146648161471) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (5273805/8388608:ℚ) (4792098252629,4792098252655) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (3176653/8388608:ℚ) (2145800882631,2145800882657) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw12,pw95,![pw100,pw101,pw102,pw103]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw34.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010 : Fin 3 → ℚ := ![(54375/131072:ℚ), (79731/2097152:ℚ), (940665/4194304:ℚ)]

private def mixed_111010 : ℚ := (131877/1048576:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 2 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt14 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw15,pw80,pw13] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw104 := cornerPower qLo qHi (32770747/33554432:ℚ) (9632358931238,9632358931244) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (34338117/33554432:ℚ) (10372698638718,10372698638723) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (17560901/33554432:ℚ) (3583468870393,3583468870421) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw104,pw105,pw106,pw106]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw80.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw109 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_111011 : Fin 3 → ℚ := ![(466263/1048576:ℚ), (479599/4194304:ℚ), (2802249/16777216:ℚ)]

private def mixed_111011 : ℚ := (90193/1048576:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 2 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw108,pw109,pw110] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw111 := cornerPower qLo qHi (14115161/16777216:ℚ) (7604555414707,7604555414724) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (11050663/16777216:ℚ) (5159365265994,5159365266020) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (15244967/16777216:ℚ) (8591638770081,8591638770093) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (6856359/16777216:ℚ) (2421262153604,2421262153630) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw95,pw12,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (31037323/33554432:ℚ) (8837394399015,8837394399025) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (27682933/33554432:ℚ) (7372176690260,7372176690278) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (19294325/33554432:ℚ) (4160076655843,4160076655871) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw95,pw95,![pw115,pw116,pw116,pw117]⟩

private def shift_111100 : Fin 3 → ℚ := ![(-124713/1048576:ℚ), (-752479/2097152:ℚ), (2060091/4194304:ℚ)]

private def mixed_111100 : ℚ := (964087/1048576:ℚ)

private def form_111100 : CornerBilinear := cornerBilinearOf 2 shift_111100 mixed_111100

private theorem check_111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100) (cross:=mixed_111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100) (ps:=profiles) box_111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt22 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw69,pw79,pw74] (by decide +kernel) (gx:=gap7Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_111101 : RayRectangle := box_11110.half false true

private def pw118 := cornerPower qLo qHi (16507597/16777216:ℚ) (9746487801305,9746487801310) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (12852531/16777216:ℚ) (6554964303048,6554964303070) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (17046835/16777216:ℚ) (10255906692413,10255906692417) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw95,![pw118,pw119,pw120,pw119]⟩

private def shift_111101 : Fin 3 → ℚ := ![(-1089741/4194304:ℚ), (-1918871/4194304:ℚ), (10013031/16777216:ℚ)]

private def mixed_111101 : ℚ := (551029/524288:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 2 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt16 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw14,pw108,pw35] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw121 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (30403997/33554432:ℚ) (8553289208925,8553289208937) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (32510563/33554432:ℚ) (9511428637966,9511428637972) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (19927651/33554432:ℚ) (4378575471729,4378575471757) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (15733347/33554432:ℚ) (3010649746663,3010649746690) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw12,pw121,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (251057/262144:ℚ) (9338004488297,9338004488304) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (240463/262144:ℚ) (8721217616131,8721217616142) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (207695/262144:ℚ) (6914141945923,6914141945943) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (174927/262144:ℚ) (5266825333420,5266825333445) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw95,pw121,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw80.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111100 : Fin 3 → ℚ := ![(1975833/4194304:ℚ), (790391/2097152:ℚ), (-127107/2097152:ℚ)]

private def mixed_1111100 : ℚ := (17399/131072:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw107,pw14,pw38] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw131 := cornerPower qLo qHi (33177253/33554432:ℚ) (9822424038738,9822424038742) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (33931611/33554432:ℚ) (10178747468371,10178747468375) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (25543003/33554432:ℚ) (6489584808706,6489584808728) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw95,pw0,![pw131,pw132,pw133,pw133]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw73.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1111101 : Fin 3 → ℚ := ![(-3405273/2097152:ℚ), (-182449/131072:ℚ), (24950169/16777216:ℚ)]

private def mixed_1111101 : ℚ := (1324793/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt23 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw134,pw55,pw35] (by decide +kernel) (gx:=gap7Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw135 := cornerPower qLo qHi (16769101/16777216:ℚ) (9992334752690,9992334752693) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (14688179/16777216:ℚ) (8099633009329,8099633009344) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (16785331/16777216:ℚ) (10007667416431,10007667416434) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw121,![pw135,pw136,pw137,pw136]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(-1233357/4194304:ℚ), (-181429/524288:ℚ), (4305357/8388608:ℚ)]

private def mixed_1111110 : ℚ := (574965/524288:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 2 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt28 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw79,pw134,pw69] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def pw138 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw138,pw139,pw139,pw139]⟩

private def shift_1111111 : Fin 3 → ℚ := ![(3639889/4194304:ℚ), (709417/1048576:ℚ), (-400071/1048576:ℚ)]

private def mixed_1111111 : ℚ := (-121213/524288:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 2 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw134,pw134,pw15] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(19/40:ℚ), (87/400:ℚ), (87/400:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (99/400:ℚ), (99/400:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (39/400:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (63/400:ℚ), (3/100:ℚ)], ![(193/400:ℚ), (27/80:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (69/800:ℚ), (69/800:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (57/400:ℚ), (3/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(298887871/1000000000:ℚ), (60134169/200000000:ℚ), (100110321/250000000:ℚ)], ![(273572201/1000000000:ℚ), (270607699/1000000000:ℚ), (4558201/10000000:ℚ)], ![(179692549/1000000000:ℚ), (26306309/62500000:ℚ), (399406507/1000000000:ℚ)], ![(182946937/1000000000:ℚ), (361546189/1000000000:ℚ), (227753437/500000000:ℚ)], ![(175301353/1000000000:ℚ), (210945103/500000000:ℚ), (402808441/1000000000:ℚ)], ![(294235591/1000000000:ℚ), (293917211/1000000000:ℚ), (205923599/500000000:ℚ)], ![(13254459/50000000:ℚ), (265114047/1000000000:ℚ), (469796773/1000000000:ℚ)], ![(44175909/250000000:ℚ), (82378231/200000000:ℚ), (411405209/1000000000:ℚ)], ![(84668467/500000000:ℚ), (10384459/25000000:ℚ), (207642353/500000000:ℚ)], ![(21157651/125000000:ℚ), (360768399/1000000000:ℚ), (469970393/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamLowStrip110Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(11/25:ℚ), (57/160:ℚ), (91/800:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (19/50:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (333/800:ℚ), (91/800:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (3/50:ℚ), (3/50:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)], ![(363/800:ℚ), (137/400:ℚ), (91/800:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (43/400:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (91/800:ℚ), (67/800:ℚ)], ![(23/50:ℚ), (9/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (317/800:ℚ), (91/800:ℚ), (3/100:ℚ)], ![(23/50:ℚ), (23/50:ℚ), (1/25:ℚ), (1/25:ℚ)], ![(23/50:ℚ), (23/50:ℚ), (1/20:ℚ), (3/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(100331627/500000000:ℚ), (200392243/500000000:ℚ), (19927613/50000000:ℚ)], ![(89121439/500000000:ℚ), (41234373/100000000:ℚ), (25588337/62500000:ℚ)], ![(142694239/1000000000:ℚ), (104800669/250000000:ℚ), (87620617/200000000:ℚ)], ![(23640981/200000000:ℚ), (223503357/500000000:ℚ), (434788381/1000000000:ℚ)], ![(118357943/1000000000:ℚ), (440365933/1000000000:ℚ), (110319031/250000000:ℚ)], ![(40043803/200000000:ℚ), (401207153/1000000000:ℚ), (49821729/125000000:ℚ)], ![(38871747/200000000:ℚ), (161609/400000:ℚ), (80323753/200000000:ℚ)], ![(12137367/62500000:ℚ), (201888899/500000000:ℚ), (40202433/100000000:ℚ)], ![(89430953/500000000:ℚ), (204875427/500000000:ℚ), (10284681/25000000:ℚ)], ![(28605757/200000000:ℚ), (409323251/1000000000:ℚ), (111911991/250000000:ℚ)], ![(39795629/500000000:ℚ), (230755607/500000000:ℚ), (57362191/125000000:ℚ)], ![(39795629/500000000:ℚ), (115104809/250000000:ℚ), (229994753/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(19/40:ℚ), (87/400:ℚ), (87/400:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (99/400:ℚ), (99/400:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (39/400:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (63/400:ℚ), (3/100:ℚ)], ![(193/400:ℚ), (27/80:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (69/800:ℚ), (69/800:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (57/400:ℚ), (3/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(298887871/1000000000:ℚ), (60134169/200000000:ℚ), (100110321/250000000:ℚ)], ![(273572201/1000000000:ℚ), (270607699/1000000000:ℚ), (4558201/10000000:ℚ)], ![(179692549/1000000000:ℚ), (26306309/62500000:ℚ), (399406507/1000000000:ℚ)], ![(182946937/1000000000:ℚ), (361546189/1000000000:ℚ), (227753437/500000000:ℚ)], ![(175301353/1000000000:ℚ), (210945103/500000000:ℚ), (402808441/1000000000:ℚ)], ![(294235591/1000000000:ℚ), (293917211/1000000000:ℚ), (205923599/500000000:ℚ)], ![(13254459/50000000:ℚ), (265114047/1000000000:ℚ), (469796773/1000000000:ℚ)], ![(44175909/250000000:ℚ), (82378231/200000000:ℚ), (411405209/1000000000:ℚ)], ![(84668467/500000000:ℚ), (10384459/25000000:ℚ), (207642353/500000000:ℚ)], ![(21157651/125000000:ℚ), (360768399/1000000000:ℚ), (469970393/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip0110Chart0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip110Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

