-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:23:38.510691+00:00
-- url     : https://prove2.me/submissions/d0f2e19e-5c4c-4503-952e-9ae26f0b7a2a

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

theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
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

structure PackedPowerRow where
  center : ℕ × ℕ
  left : ℕ × ℕ
  right : ℕ × ℕ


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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RayProfile.omittedBeta (p : RayProfile) (j : Fin 3) : ℚ :=
  (p.coefficients j-p.weights (![2,1,0] j))/p.weights 3

def RayProfile.OmittedCoherent (p : RayProfile) : Prop :=
  0 ≤ p.weights 3 ∧ ∀ j,
    p.coefficients j = p.weights (![2,1,0] j)+p.weights 3*p.omittedBeta j

instance (p : RayProfile) : Decidable p.OmittedCoherent := by
  unfold RayProfile.OmittedCoherent
  infer_instance

def omittedCornerArgs {R : Type*} [Sub R] (x : Fin 3 → R) : Fin 4 → R :=
  ![x 0,x 1,x 2,x 2-x 0-x 1]

def omittedCornerCenter (r : RayRectangle) (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (rayPoint main ((r.horizontal.lo+r.horizontal.hi)/2) ((r.vertical.lo+r.vertical.hi)/2))

def omittedCornerX (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,1,0],![1,0,0],![1,0,0]] main)

def omittedCornerY (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,0,1],![0,0,1],![0,1,0]] main)

def RayProfile.omittedWeights (p : RayProfile) : Fin 4 → ℚ :=
  ![-p.omittedBeta 0,-p.omittedBeta 1,-p.omittedBeta 2,1]

def omittedCornerPowerRows (r : RayRectangle) (main : Fin 3)
    (data : Fin 4 → PackedPowerRow) (i : Fin 4) : PowerRowCertificate :=
  let c := omittedCornerCenter r main i
  let range := affineArgumentInterval c (omittedCornerX main i) (omittedCornerY main i)
    r.horizontal.radius r.vertical.radius
  ⟨powerIntervalFromScaled |c| (data i).center,
    powerIntervalFromScaled |range.lo| (data i).left,
    powerIntervalFromScaled |range.hi| (data i).right⟩

def OmittedCornerValid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (data : Fin 4 → PackedPowerRow) (profiles : List RayProfile) : Prop :=
  let c := omittedCornerCenter r main
  let u := omittedCornerX main
  let v := omittedCornerY main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  let powers := omittedCornerPowerRows r main data
  (∀ i,(powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => p.weights 3 = 0 ∨
      affinePowerBound p.omittedWeights u v (fun i => (powers i).center.values)
        (fun i => (powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (data : Fin 4 → PackedPowerRow)
    (profiles : List RayProfile) : Decidable (OmittedCornerValid r main lo hi data profiles) := by
  unfold OmittedCornerValid
  infer_instance

theorem omittedCornerArgs_affine (r : RayRectangle) (main : Fin 3) (x y : ℝ) (i : Fin 4) :
    omittedCornerArgs (rayPoint main x y) i =
      (omittedCornerCenter r main i:ℝ)+(omittedCornerX main i:ℝ)*
        (x-((r.horizontal.lo+r.horizontal.hi)/2:ℚ))+(omittedCornerY main i:ℝ)*
        (y-((r.vertical.lo+r.vertical.hi)/2:ℚ)) := by
  fin_cases main <;> fin_cases i <;> simp [omittedCornerCenter,omittedCornerX,omittedCornerY,
    omittedCornerArgs, rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

private theorem omittedCorner_budget {q : ℝ} {p : RayProfile} (hp : p.OmittedCoherent)
    (x : Fin 3 → ℝ) (h : p.weights 3 = 0 ∨
      moment q (x 2-x 0-x 1) - (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)) ≤ 0) :
    RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      x (x 0+x 1-x 2) := by
  have hRow (i : Fin 4) : (signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2))/2 =
      (![x 2,-x 1,-x 0,x 2-x 0-x 1] : Fin 4 → ℝ) i := by
    fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hCoeffs (j : Fin 3) : (p.coefficients j:ℝ) =
      (p.weights (![2,1,0] j):ℝ)+(p.weights 3:ℝ)*(p.omittedBeta j:ℝ) := by
    exact_mod_cast hp.2 j
  have hE : (p.weights 3:ℝ)*(moment q (x 2-x 0-x 1)-
      (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)))≤0 := by
    rcases h with h₀ | h₁
    · simp [h₀]
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hp.1) h₁
  unfold RayBudget
  simp_rw [hRow,hCoeffs]
  rw [Fin.sum_univ_four,Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hE
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,moment_even] at ⊢
  nlinarith only [hE]

theorem omittedCorner_centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-((r.lo+r.hi)/2:ℚ)| ≤ (r.radius:ℝ) := by
  unfold RatInterval.radius
  push_cast
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

theorem adaptiveCornerCheck_omitted {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {lo hi : ℚ} {q : ℝ} (data : Fin 4 → PackedPowerRow) (hlo : 1<lo)
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) (hm : ps.Forall RayProfile.OmittedCoherent)
    (H : OmittedCornerValid r main lo hi data ps) : AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let R := rayPoint main x y
  refine ⟨R 0+R 1-R 2,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  obtain ⟨valid,check⟩ := H
  rcases List.forall_iff_forall_mem.mp check p hp with h₀ | h₁
  · exact Or.inl h₀
  · right
    have HB := affinePowerSum_nonpos_of_certificate p.omittedWeights (omittedCornerCenter r main)
      (omittedCornerX main) (omittedCornerY main) (omittedCornerPowerRows r main data)
      hlo hl hh valid h₁ (omittedCorner_centered hx) (omittedCorner_centered hy)
    unfold affinePowerSum at HB
    simp_rw [← omittedCornerArgs_affine] at HB
    rw [Fin.sum_univ_four] at HB
    rw [Fin.sum_univ_three]
    simp only [RayProfile.omittedWeights,omittedCornerArgs,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Rat.cast_neg,Rat.cast_one,one_mul] at HB
    linarith only [HB]


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox1001100Ray2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(971846817/2097152000:ℚ), (3571556151/8388608000:ℚ), (929664581/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(995046561/2097152000:ℚ), (347875717/838860800:ℚ), (464832293/4194304000:ℚ)]⟩,
  ⟨![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)]⟩,
  ⟨![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(995046561/2097152000:ℚ), (1785778073/4194304000:ℚ), (83686561/838860800:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1504527/4194304:ℚ) (1969154198766,1969154198790) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2689777/4194304:ℚ) (4945287938223,4945287938249) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (5698831/4194304:ℚ) (16255469490865,16255469490921) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1869243/8388608:ℚ) (925904495685,925904495703) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2325061/8388608:ℚ) (1308491337405,1308491337426) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (14452155/8388608:ℚ) (23682952131229,23682952131369) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (21458323/33554432:ℚ) (4923489441334,4923489441360) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (12096109/33554432:ℚ) (1984707263982,1984707264006) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (4681107/33554432:ℚ) (440779085441,440779085453) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (38235539/33554432:ℚ) (12299708913617,12299708913637) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-1033499/8388608:ℚ), (876735/16777216:ℚ), (-7051607/8388608:ℚ)]

private def mixed_000 : ℚ := (-959565/4194304:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw18,pw19] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw20 := cornerPower qLo qHi (2041373/4194304:ℚ) (3193910405215,3193910405243) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (55779/4194304:ℚ) (10624549015,10624549019) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (6235677/4194304:ℚ) (18748568622253,18748568622335) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw20,pw21,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (3826777/8388608:ℚ) (2882403926556,2882403926583) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (4561831/8388608:ℚ) (3808000950066,3808000950094) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (12215385/8388608:ℚ) (18142337226913,18142337226989) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (2887349/4194304:ℚ) (5533265289374,5533265289399) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (790197/4194304:ℚ) (709613398772,709613398788) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (1306955/4194304:ℚ) (1575346696567,1575346696589) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (4984501/4194304:ℚ) (13146544469892,13146544469919) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw26,pw27,pw28,pw29]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(335391/1048576:ℚ), (149231/2097152:ℚ), (-3528315/4194304:ℚ)]

private def mixed_0010 : ℚ := (132791/524288:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw31,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (19371947/33554432:ℚ) (4186634083015,4186634083042) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (2594731/33554432:ℚ) (173007315694,173007315702) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (5793877/33554432:ℚ) (618046740537,618046740551) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (44537771/33554432:ℚ) (15664496777703,15664496777753) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (13329341/16777216:ℚ) (6944555722165,6944555722185) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3447875/16777216:ℚ) (814448973868,814448973885) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (746429/16777216:ℚ) (72037135137,72037135142) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (17523645/16777216:ℚ) (10714280295995,10714280296003) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-1006055/4194304:ℚ), (-1057523/8388608:ℚ), (-15081825/16777216:ℚ)]

private def mixed_00110 : ℚ := (-539849/524288:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw18,pw45,pw46] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw47 := cornerPower qLo qHi (24553063/33554432:ℚ) (6095495405808,6095495405831) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (612761/33554432:ℚ) (17563377338,17563377342) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (41330279/33554432:ℚ) (13914523595370,13914523595404) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw47,pw48,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (13708975/16777216:ℚ) (7260644189599,7260644189618) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (1126063/16777216:ℚ) (138226025011,138226025018) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (3068241/16777216:ℚ) (676965351869,676965351885) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (17903279/16777216:ℚ) (11084498417807,11084498417818) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw50,pw51,pw52,pw53]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2191375/4194304:ℚ), (-62427/2097152:ℚ), (-3739973/4194304:ℚ)]

private def mixed_001110 : ℚ := (430979/524288:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw55,pw56,pw57] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw58 := cornerPower qLo qHi (12894961/16777216:ℚ) (6589295792162,6589295792184) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (312049/16777216:ℚ) (18081189075,18081189079) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (1785103/16777216:ℚ) (286907401711,286907401721) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (19186417/16777216:ℚ) (12369782924223,12369782924244) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (1849901/2097152:ℚ) (8196887781721,8196887781735) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (247251/2097152:ℚ) (337578852094,337578852105) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (14893/2097152:ℚ) (3930736552,3930736555) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (2112045/2097152:ℚ) (10112790237903,10112790237907) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw67.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-421291/1048576:ℚ), (-1317065/4194304:ℚ), (-7880467/8388608:ℚ)]

private def mixed_0011110 : ℚ := (-1702875/524288:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw55,pw67,pw69] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw70 := cornerPower qLo qHi (28667391/33554432:ℚ) (7792005216460,7792005216476) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (692737/33554432:ℚ) (21332929803,21332929807) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (37055999/33554432:ℚ) (11703764352304,11703764352319) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw70,pw71,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (7470399/8388608:ℚ) (8321532555303,8321532555316) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (130367/8388608:ℚ) (13600663194,13600663198) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (918209/8388608:ℚ) (300088867597,300088867607) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (8518975/8388608:ℚ) (10247435578701,10247435578706) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw73,pw74,pw75,pw76]⟩

private def gap6Cap : ℚ := 4*(pw66.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw66 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(648385/1048576:ℚ), (-183247/1048576:ℚ), (-7784013/8388608:ℚ)]

private def mixed_00111110 : ℚ := (413823/262144:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw77,pw45,pw78] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def pw79 := cornerPower qLo qHi (16391815/16777216:ℚ) (9638361432291,9638361432296) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (385401/16777216:ℚ) (25266917710,25266917714) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw79,pw80,pw80,pw79]⟩

private def pw81 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_00111111 : Fin 3 → ℚ := ![(-544031/1048576:ℚ), (-402441/1048576:ℚ), (-8003207/8388608:ℚ)]

private def mixed_00111111 : ℚ := (-1971009/262144:ℚ)

private def form_00111111 : CornerBilinear := cornerBilinearOf 2 shift_00111111 mixed_00111111

private theorem check_00111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111) (cross:=mixed_00111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111) (ps:=profiles) box_00111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw67,pw67,pw82] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_0011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw83 := cornerPower qLo qHi (9148155/16777216:ℚ) (3824216421320,3824216421348) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (16017669/16777216:ℚ) (9292009251035,9292009251043) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (17536763/16777216:ℚ) (10726995409549,10726995409557) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw83,pw84,pw83,pw85]⟩

private def pw86 := cornerPower qLo qHi (13956793/16777216:ℚ) (7469769446186,7469769446204) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (11209031/16777216:ℚ) (5277046539959,5277046539985) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (5568185/16777216:ℚ) (1740977154182,1740977154205) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw86,pw87,pw88,pw86]⟩

private def gap7Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-1033499/8388608:ℚ), (27159/131072:ℚ), (-7051607/8388608:ℚ)]

private def mixed_0100 : ℚ := (-195169/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt16 pt3 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw89,pw32,pw90] (by decide +kernel) (gx:=gap0Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def pw91 := cornerPower qLo qHi (25072671/33554432:ℚ) (6301212435595,6301212435617) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (42036193/33554432:ℚ) (14293079348239,14293079348276) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw91,pw92,pw91,pw91]⟩

private def pw93 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (22846731/33554432:ℚ) (5437870108986,5437870109011) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (27484917/33554432:ℚ) (7288771618898,7288771618917) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (14458123/33554432:ℚ) (2633161632606,2633161632633) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (31235339/33554432:ℚ) (8926924317032,8926924317042) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw93,pw7,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (14771183/16777216:ℚ) (8172299144628,8172299144642) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (18783249/16777216:ℚ) (11960345078786,11960345078803) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (10576879/16777216:ℚ) (4813191853788,4813191853814) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw93,pw0,![pw98,pw99,pw100,pw100]⟩

private def pw101 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw101.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_01010 : Fin 3 → ℚ := ![(-436843/4194304:ℚ), (1935151/8388608:ℚ), (-13267321/16777216:ℚ)]

private def mixed_01010 : ℚ := (40363/1048576:ℚ)

private def form_01010 : CornerBilinear := cornerBilinearOf 2 shift_01010 mixed_01010

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010) (cross:=mixed_01010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010) (ps:=profiles) box_01010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw102,pw101,pw103] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw104 := cornerPower qLo qHi (13207659/16777216:ℚ) (6844344001950,6844344001970) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (16152469/16777216:ℚ) (9416256173207,9416256173214) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (9013355/16777216:ℚ) (3735288483075,3735288483103) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw93,pw93,![pw104,pw105,pw106,pw104]⟩

private def pw107 := cornerPower qLo qHi (31007489/33554432:ℚ) (8823934297768,8823934297779) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (27712767/33554432:ℚ) (7384773221323,7384773221341) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (14230273/33554432:ℚ) (2567694578867,2567694578893) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (22618881/33554432:ℚ) (5352165855253,5352165855278) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw7,pw93,![pw107,pw108,pw109,pw110]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw111 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_010110 : Fin 3 → ℚ := ![(-1821919/4194304:ℚ), (2049769/4194304:ℚ), (-8490505/8388608:ℚ)]

private def mixed_010110 : ℚ := (118671/262144:ℚ)

private def form_010110 : CornerBilinear := cornerBilinearOf 2 shift_010110 mixed_010110

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110) (cross:=mixed_010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110) (ps:=profiles) box_010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt17 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw89,pw32,pw111] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half false false

private def pw112 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1793525/2097152:ℚ) (7804506117405,7804506117421) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1876491/2097152:ℚ) (8384411498617,8384411498630) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1007093/2097152:ℚ) (3126754763651,3126754763679) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (1531381/2097152:ℚ) (6075453105566,6075453105589) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw112,pw93,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (31814357/33554432:ℚ) (9190623641963,9190623641971) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (35294507/33554432:ℚ) (10834313137719,10834313137728) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (19231445/33554432:ℚ) (4138608787801,4138608787829) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw112,pw0,![pw117,pw118,pw119,pw119]⟩

private def pw120 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw120.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw101.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101110 : Fin 3 → ℚ := ![(-211203/2097152:ℚ), (560901/2097152:ℚ), (-881693/1048576:ℚ)]

private def mixed_0101110 : ℚ := (9091/524288:ℚ)

private def form_0101110 : CornerBilinear := cornerBilinearOf 2 shift_0101110 mixed_0101110

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101110) (cross:=mixed_0101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101110) (ps:=profiles) box_0101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw82,pw17,pw44] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0101111 : RayRectangle := box_010111.half false true

private theorem check_0101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted (r:=box_0101111) (main:=2) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 false check_0101110 check_0101111

private theorem check_01011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw121 := cornerPower qLo qHi (24467747/33554432:ℚ) (6061959426292,6061959426315) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (17475293/33554432:ℚ) (3555820464515,3555820464542) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (7690531/33554432:ℚ) (968169043064,968169043082) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (32856355/33554432:ℚ) (9672271643238,9672271643243) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (7430259/8388608:ℚ) (8250775082853,8250775082866) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (3055501/8388608:ℚ) (2017546752467,2017546752492) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (1138803/8388608:ℚ) (422138598592,422138598604) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw125,pw126,pw127,pw125]⟩

private def gap14Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-1006055/4194304:ℚ), (269755/1048576:ℚ), (-15081825/16777216:ℚ)]

private def mixed_011000 : ℚ := (-26465/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt25 pt8 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw128,pw43,pw78] (by decide +kernel) (gx:=gap3Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw129 := cornerPower qLo qHi (32696759/33554432:ℚ) (9597912865534,9597912865539) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (17634889/33554432:ℚ) (3607428034192,3607428034220) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (7530935/33554432:ℚ) (936518283277,936518283295) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (24308151/33554432:ℚ) (5999409044960,5999409044983) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw129,pw130,pw131,pw132]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_011001 : Fin 3 → ℚ := ![(-1529101/4194304:ℚ), (1688697/4194304:ℚ), (-7845751/8388608:ℚ)]

private def mixed_011001 : ℚ := (117529/262144:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt17 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw133,pw134,pw81] (by decide +kernel) (gx:=gap3Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw135 := cornerPower qLo qHi (28009335/33554432:ℚ) (7510421275340,7510421275358) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (9739401/33554432:ℚ) (1407765050822,1407765050844) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (2843511/33554432:ℚ) (200026093662,200026093670) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (32203639/33554432:ℚ) (9369500443489,9369500443496) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (3865375/4194304:ℚ) (8785856795845,8785856795855) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (853217/4194304:ℚ) (801381464483,801381464500) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (195359/4194304:ℚ) (77464900975,77464900980) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw139,pw140,pw141,pw139]⟩

private def gap16Cap : ℚ := 4*(pw66.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw66 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101000 : Fin 3 → ℚ := ![(-421291/1048576:ℚ), (798637/2097152:ℚ), (-7880467/8388608:ℚ)]

private def mixed_01101000 : ℚ := (26069/262144:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt28 pt12 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw56,pw77,pw103] (by decide +kernel) (gx:=gap5Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw142 := cornerPower qLo qHi (8070175/8388608:ℚ) (9405061026175,9405061026182) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (2415585/8388608:ℚ) (1390151608157,1390151608179) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (730143/8388608:ℚ) (208685767273,208685767282) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (7021599/8388608:ℚ) (7543197907889,7543197907907) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw142,pw143,pw144,pw145]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw67.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_01101001 : Fin 3 → ℚ := ![(-585257/1048576:ℚ), (1093453/2097152:ℚ), (-8027875/8388608:ℚ)]

private def mixed_01101001 : ℚ := (354001/262144:ℚ)

private def form_01101001 : CornerBilinear := cornerBilinearOf 2 shift_01101001 mixed_01101001

private theorem check_01101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001) (cross:=mixed_01101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001) (ps:=profiles) box_01101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt26 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw18,pw146,pw89] (by decide +kernel) (gx:=gap5Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw147 := cornerPower qLo qHi (7848357/8388608:ℚ) (8998640677340,8998640677350) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (540251/8388608:ℚ) (129467322543,129467322550) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (15963/8388608:ℚ) (487517299,487517302) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (8372645/8388608:ℚ) (9969855939202,9969855939205) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw66,pw3,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (32326365/33554432:ℚ) (9426157056687,9426157056694) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (5422371/33554432:ℚ) (556424228634,556424228648) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (869085/33554432:ℚ) (30560439413,30560439417) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (30229213/33554432:ℚ) (8475487036323,8475487036336) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw66,pw42,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw156 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw156.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw157 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_011010100 : Fin 3 → ℚ := ![(-186609/262144:ℚ), (777931/1048576:ℚ), (-2051403/2097152:ℚ)]

private def mixed_011010100 : ℚ := (391647/131072:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt29 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw55,pw156,pw157] (by decide +kernel) (gx:=gap18Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw158 := cornerPower qLo qHi (31777657/33554432:ℚ) (9173825536252,9173825536260) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (3873927/33554432:ℚ) (326543919913,326543919924) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (320377/33554432:ℚ) (6283988508,6283988512) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw158,pw159,pw160,pw158]⟩

private def pw161 := cornerPower qLo qHi (32164559/33554432:ℚ) (9351485585873,9351485585881) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1389873/33554432:ℚ) (64321155448,64321155454) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (341297/33554432:ℚ) (6946661065,6946661069) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33213135/33554432:ℚ) (9839266719764,9839266719768) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw155,pw3,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (16297053/16777216:ℚ) (9550196914659,9550196914665) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1528739/16777216:ℚ) (224401797134,224401797143) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (44125/16777216:ℚ) (814218550,814218553) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (15772765/16777216:ℚ) (9067840768818,9067840768827) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw155,pw66,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw170 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw170.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := 4*(pw155.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw155 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(-246843/524288:ℚ), (573711/1048576:ℚ), (-8079237/8388608:ℚ)]

private def mixed_01101010100 : ℚ := (-22659/16384:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw67,pw170,pw81] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def box_0110101010100 : RayRectangle := box_011010101010.half false false

private def pw171 := cornerPower qLo qHi (2026921/2097152:ℚ) (9474439181429,9474439181435) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (135767/2097152:ℚ) (130538920245,130538920252) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (4695/2097152:ℚ) (630751638,630751641) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw155,pw155,![pw171,pw172,pw173,pw171]⟩

private def pw174 := cornerPower qLo qHi (16245957/16777216:ℚ) (9502782484737,9502782484744) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (531259/16777216:ℚ) (42022866938,42022866943) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (269115/16777216:ℚ) (14300059607,14300059611) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (16508101/16777216:ℚ) (9746959448974,9746959448978) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw169,pw3,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (32903181/33554432:ℚ) (9694128923024,9694128923029) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (1699827/33554432:ℚ) (88496579031,88496579037) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (126963/33554432:ℚ) (1449124073,1449124076) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (32378893/33554432:ℚ) (9450445180270,9450445180277) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw169,pw155,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw183 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw183.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw169.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw169 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010100 : Fin 3 → ℚ := ![(-65211/262144:ℚ), (-32069/524288:ℚ), (-16042053/16777216:ℚ)]

private def mixed_0110101010100 : ℚ := (-72545/4096:ℚ)

private def form_0110101010100 : CornerBilinear := cornerBilinearOf 2 shift_0110101010100 mixed_0110101010100

private theorem check_0110101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010100) (cross:=mixed_0110101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010100) (ps:=profiles) box_0110101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw170,pw81] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_0110101010101 : RayRectangle := box_011010101010.half false true

private def box_01101010101010 : RayRectangle := box_0110101010101.half true false

private def pw184 := cornerPower qLo qHi (2042505/2097152:ℚ) (9590154034548,9590154034554) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (87415/2097152:ℚ) (64965396677,64965396683) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (21879/2097152:ℚ) (7231600733,7231600737) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw169,pw169,![pw184,pw185,pw186,pw184]⟩

private def pw187 := cornerPower qLo qHi (16503389/16777216:ℚ) (9742550246368,9742550246373) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (535971/16777216:ℚ) (42615147456,42615147461) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (273827/16777216:ℚ) (14698935041,14698935045) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (16241245/16777216:ℚ) (9498414381265,9498414381271) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw169,![pw187,pw188,pw189,pw190]⟩

private def gap23Cap : ℚ := 4*(pw182.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw182 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := 4*(pw182.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw182 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101010 : Fin 3 → ℚ := ![(-7393/65536:ℚ), (9749/65536:ℚ), (-8003207/8388608:ℚ)]

private def mixed_01101010101010 : ℚ := (-17491/2048:ℚ)

private def form_01101010101010 : CornerBilinear := cornerBilinearOf 2 shift_01101010101010 mixed_01101010101010

private theorem check_01101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101010) (cross:=mixed_01101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101010) (ps:=profiles) box_01101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt39 pt15 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw156,pw170,pw81] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_01101010101011 : RayRectangle := box_0110101010101.half true true

private def pw191 := cornerPower qLo qHi (16652941/16777216:ℚ) (9882850626099,9882850626103) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (648563/16777216:ℚ) (57652232634,57652232639) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (124275/16777216:ℚ) (4202397497,4202397501) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (16128653/16777216:ℚ) (9394260371569,9394260371576) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw155,![pw191,pw192,pw193,pw194]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw183.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101011 : Fin 3 → ℚ := ![(11449/262144:ℚ), (-1155/8192:ℚ), (-7965229/8388608:ℚ)]

private def mixed_01101010101011 : ℚ := (-76003/4096:ℚ)

private def form_01101010101011 : CornerBilinear := cornerBilinearOf 2 shift_01101010101011 mixed_01101010101011

private theorem check_01101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101011) (cross:=mixed_01101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101011) (ps:=profiles) box_01101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt38 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw156,pw170,pw81] (by decide +kernel) (gx:=gap23Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_0110101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101 :=
  adaptiveCornerCheck_split box_0110101010101 true check_01101010101010 check_01101010101011

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_split box_011010101010 false check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def box_0110101010110 : RayRectangle := box_011010101011.half false false

private def pw195 := cornerPower qLo qHi (33043493/33554432:ℚ) (9759732229770,9759732229775) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (2608091/33554432:ℚ) (174421319730,174421319737) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (13349/33554432:ℚ) (40799060,40799063) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (31470629/33554432:ℚ) (9033739474748,9033739474757) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw169,pw66,![pw195,pw196,pw197,pw198]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw170.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010110 : Fin 3 → ℚ := ![(-233359/262144:ℚ), (203517/262144:ℚ), (-4120289/4194304:ℚ)]

private def mixed_0110101010110 : ℚ := (11529/4096:ℚ)

private def form_0110101010110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010110 mixed_0110101010110

private theorem check_0110101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010110) (cross:=mixed_0110101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010110) (ps:=profiles) box_0110101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt35 pt38 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw170,pw89] (by decide +kernel) (gx:=gap21Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_0110101010111 : RayRectangle := box_011010101011.half false true

private def box_01101010101110 : RayRectangle := box_0110101010111.half false false

private def pw199 := cornerPower qLo qHi (33121597/33554432:ℚ) (9796320700619,9796320700623) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1481411/33554432:ℚ) (71163615881,71163615886) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (170691/33554432:ℚ) (2316467784,2316467787) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (32335165/33554432:ℚ) (9430224430039,9430224430046) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw182,pw155,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (16645815/16777216:ℚ) (9876148667570,9876148667574) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1179977/16777216:ℚ) (148861283829,148861283836) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (329/16777216:ℚ) (345740,345743) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (15728311/16777216:ℚ) (9027367563530,9027367563540) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw182,pw66,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw208 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw208.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw208 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101110 : Fin 3 → ℚ := ![(-57623/131072:ℚ), (162267/262144:ℚ), (-16363043/16777216:ℚ)]

private def mixed_01101010101110 : ℚ := (-29721/4096:ℚ)

private def form_01101010101110 : CornerBilinear := cornerBilinearOf 2 shift_01101010101110 mixed_01101010101110

private theorem check_01101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101110) (cross:=mixed_01101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101110) (ps:=profiles) box_01101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw170,pw89] (by decide +kernel) (gx:=gap27Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_01101010101111 : RayRectangle := box_0110101010111.half false true

private def box_011010101011110 : RayRectangle := box_01101010101111.half true false

private def pw209 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (33234777/33554432:ℚ) (9849430423588,9849430423592) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (1892519/33554432:ℚ) (104916076495,104916076502) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (57511/33554432:ℚ) (413043080,413043083) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (31924057/33554432:ℚ) (9240902454647,9240902454655) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw182,pw209,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (16721351/16777216:ℚ) (9947275127953,9947275127956) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (842297/16777216:ℚ) (87242904040,87242904046) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (55865/16777216:ℚ) (1183391539,1183391542) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (15934919/16777216:ℚ) (9216039601417,9216039601425) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw209,![pw214,pw215,pw216,pw217]⟩

private def gap28Cap : ℚ := 4*(pw207.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw207 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw170.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011110 : Fin 3 → ℚ := ![(-5933/131072:ℚ), (31331/65536:ℚ), (-8127513/8388608:ℚ)]

private def mixed_011010101011110 : ℚ := (-2955/256:ℚ)

private def form_011010101011110 : CornerBilinear := cornerBilinearOf 2 shift_011010101011110 mixed_011010101011110

private theorem check_011010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011110) (cross:=mixed_011010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011110) (ps:=profiles) box_011010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt41 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw156,pw170,pw89] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_011010101011111 : RayRectangle := box_01101010101111.half true true

private theorem check_011010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011111 :=
  adaptiveCornerCheck_omitted (r:=box_011010101011111) (main:=2) ![⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9207176050528,9207176050536),
    (9629511313651,9629511313660),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101111 :=
  adaptiveCornerCheck_split box_01101010101111 true check_011010101011110 check_011010101011111

private theorem check_0110101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010111 :=
  adaptiveCornerCheck_split box_0110101010111 false check_01101010101110 check_01101010101111

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_split box_011010101011 false check_0110101010110 check_0110101010111

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw218 := cornerPower qLo qHi (33061579/33554432:ℚ) (9768200271399,9768200271403) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (4687157/33554432:ℚ) (441682341503,441682341516) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (555723/33554432:ℚ) (15043667391,15043667395) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (29915851/33554432:ℚ) (8336657300136,8336657300149) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw155,pw42,![pw218,pw219,pw220,pw221]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw156.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010110 : Fin 3 → ℚ := ![(-93349/131072:ℚ), (331169/524288:ℚ), (-16247101/16777216:ℚ)]

private def mixed_01101010110 : ℚ := (81235/32768:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt32 pt35 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw45,pw170,pw89] (by decide +kernel) (gx:=gap19Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private def box_011010101110 : RayRectangle := box_01101010111.half false false

private def box_0110101011100 : RayRectangle := box_011010101110.half true false

private def pw222 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (8201177/8388608:ℚ) (9648185157679,9648185157684) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (973863/8388608:ℚ) (329424347721,329424347732) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (74713/8388608:ℚ) (5628093843,5628093847) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (7676889/8388608:ℚ) (8689035887694,8689035887705) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw155,pw222,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (33206839/33554432:ℚ) (9836310664879,9836310664883) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (3493321/33554432:ℚ) (277176418812,277176418822) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (176695/33554432:ℚ) (2446934348,2446934351) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (30585399/33554432:ℚ) (8634314411032,8634314411043) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw169,pw222,![pw227,pw228,pw229,pw230]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw156.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101011100 : Fin 3 → ℚ := ![(-281755/262144:ℚ), (204099/262144:ℚ), (-4120871/4194304:ℚ)]

private def mixed_0110101011100 : ℚ := (5907/1024:ℚ)

private def form_0110101011100 : CornerBilinear := cornerBilinearOf 2 shift_0110101011100 mixed_0110101011100

private theorem check_0110101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101011100) (cross:=mixed_0110101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101011100) (ps:=profiles) box_0110101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt48 pt42 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw67,pw170,pw89] (by decide +kernel) (gx:=gap21Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_0110101011101 : RayRectangle := box_011010101110.half true true

private theorem check_0110101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011101 :=
  adaptiveCornerCheck_omitted (r:=box_0110101011101) (main:=2) ![⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9344872755736,9344872755750),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101110 :=
  adaptiveCornerCheck_split box_011010101110 true check_0110101011100 check_0110101011101

private def box_011010101111 : RayRectangle := box_01101010111.half false true

private theorem check_011010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101111 :=
  adaptiveCornerCheck_omitted (r:=box_011010101111) (main:=2) ![⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9248618931175,9248618931191),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_split box_01101010111 false check_011010101110 check_011010101111

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def box_0110101100 : RayRectangle := box_011010110.half true false

private def pw231 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (31590497/33554432:ℚ) (9088336336695,9088336336704) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (8255391/33554432:ℚ) (1083274277122,1083274277141) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (2230369/33554432:ℚ) (136115528560,136115528567) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (29493345/33554432:ℚ) (8150816424807,8150816424821) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw42,pw231,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (2059169/2097152:ℚ) (9714460762728,9714460762733) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (431199/2097152:ℚ) (815091905661,815091905677) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (93089/2097152:ℚ) (71774674103,71774674108) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (1797025/2097152:ℚ) (7828659211308,7828659211324) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw66,pw231,![pw236,pw237,pw238,pw239]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw67.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101100 : Fin 3 → ℚ := ![(-449105/1048576:ℚ), (475395/1048576:ℚ), (-1975769/2097152:ℚ)]

private def mixed_0110101100 : ℚ := (23579/32768:ℚ)

private def form_0110101100 : CornerBilinear := cornerBilinearOf 2 shift_0110101100 mixed_0110101100

private theorem check_0110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101100) (cross:=mixed_0110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101100) (ps:=profiles) box_0110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt50 pt32 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw43,pw77,pw111] (by decide +kernel) (gx:=gap18Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_0110101101 : RayRectangle := box_011010110.half true true

private theorem check_0110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101101 :=
  adaptiveCornerCheck_omitted (r:=box_0110101101) (main:=2) ![⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_split box_011010110 true check_0110101100 check_0110101101

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted (r:=box_011010111) (main:=2) ![⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def box_01101100 : RayRectangle := box_0110110.half true false

private def box_011011000 : RayRectangle := box_01101100.half false false

private def pw240 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (3899881/4194304:ℚ) (8910490973860,8910490973870) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (1867287/4194304:ℚ) (2773107989372,2773107989399) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (754153/4194304:ℚ) (658999741940,658999741955) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (3375593/4194304:ℚ) (7087979629891,7087979629910) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw15,pw240,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (30988123/33554432:ℚ) (8815201060910,8815201060921) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (10954917/33554432:ℚ) (1696231256605,1696231256628) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (3725147/33554432:ℚ) (306891268422,306891268432) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (28890971/33554432:ℚ) (7888543924410,7888543924425) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw231,pw15,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (16221167/16777216:ℚ) (9479810046292,9479810046298) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (6847505/16777216:ℚ) (2416308305553,2416308305579) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (2589679/16777216:ℚ) (517421179573,517421179586) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (13075439/16777216:ℚ) (6736064343027,6736064343048) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw231,pw240,![pw249,pw250,pw251,pw252]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw45.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011011000 : Fin 3 → ℚ := ![(-266113/1048576:ℚ), (89293/262144:ℚ), (-1905819/2097152:ℚ)]

private def mixed_011011000 : ℚ := (23801/131072:ℚ)

private def form_011011000 : CornerBilinear := cornerBilinearOf 2 shift_011011000 mixed_011011000

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011000) (cross:=mixed_011011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011000) (ps:=profiles) box_011011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt52 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw31,pw45,pw68] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_011011001 : RayRectangle := box_01101100.half false true

private theorem check_011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011001 :=
  adaptiveCornerCheck_omitted (r:=box_011011001) (main:=2) ![⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_split box_01101100 false check_011011000 check_011011001

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted (r:=box_01101101) (main:=2) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted (r:=box_0110111) (main:=2) ![⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def box_011100 : RayRectangle := box_01110.half true false

private def box_0111000 : RayRectangle := box_011100.half false false

private def box_01110000 : RayRectangle := box_0111000.half true false

private def pw253 := cornerPower qLo qHi (29458855/33554432:ℚ) (8135714208909,8135714208923) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (25067097/33554432:ℚ) (6298992291132,6298992291154) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (12681639/33554432:ℚ) (2139120527130,2139120527155) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (25264551/33554432:ℚ) (6377814806471,6377814806494) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw7,pw112,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (30282683/33554432:ℚ) (8499260451039,8499260451051) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (20048965/33554432:ℚ) (4420898680798,4420898680825) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (9311163/33554432:ℚ) (1310927057890,1310927057911) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (26088379/33554432:ℚ) (6710566219045,6710566219066) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw240,pw7,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (7953431/8388608:ℚ) (9190333812851,9190333812859) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (5678057/8388608:ℚ) (5387216935483,5387216935509) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (2710551/8388608:ℚ) (1668653545793,1668653545816) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (5856279/8388608:ℚ) (5657673073144,5657673073168) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw240,pw112,![pw261,pw262,pw263,pw264]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw18.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw265 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_01110000 : Fin 3 → ℚ := ![(-328857/2097152:ℚ), (608795/2097152:ℚ), (-7329665/8388608:ℚ)]

private def mixed_01110000 : ℚ := (3557/65536:ℚ)

private def form_01110000 : CornerBilinear := cornerBilinearOf 2 shift_01110000 mixed_01110000

private theorem check_01110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110000) (cross:=mixed_01110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110000) (ps:=profiles) box_01110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw101,pw265,pw54] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_01110001 : RayRectangle := box_0111000.half true true

private theorem check_01110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110001 :=
  adaptiveCornerCheck_omitted (r:=box_01110001) (main:=2) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_split box_0111000 true check_01110000 check_01110001

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted (r:=box_011101) (main:=2) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=2) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw266 := cornerPower qLo qHi (19248571/33554432:ℚ) (4144451715032,4144451715060) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (22694469/33554432:ℚ) (5380542064424,5380542064450) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (44414395/33554432:ℚ) (15595776406377,15595776406426) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw266,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (13472747/16777216:ℚ) (7063346994856,7063346994875) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (5084139/16777216:ℚ) (1507276791794,1507276791816) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (7498773/16777216:ℚ) (2790561239517,2790561239544) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (17667051/16777216:ℚ) (10853583774120,10853583774129) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw274 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(442363/4194304:ℚ), (149231/2097152:ℚ), (-3528315/4194304:ℚ)]

private def mixed_10000 : ℚ := (94761/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw273,pw133,pw274] (by decide +kernel) (gx:=gap14Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw275 := cornerPower qLo qHi (23202319/33554432:ℚ) (5572623326202,5572623326227) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (27129329/33554432:ℚ) (7139877841243,7139877841262) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (39979535/33554432:ℚ) (13200682456173,13200682456201) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw275,pw275,pw276,pw277]⟩

private def pw278 := cornerPower qLo qHi (15632817/16777216:ℚ) (8940651099217,8940651099227) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (7244209/16777216:ℚ) (2641911904588,2641911904614) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (9533007/16777216:ℚ) (4082325041772,4082325041799) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw278,pw279,pw280,pw278]⟩

private def shift_10001 : Fin 3 → ℚ := ![(-123057/1048576:ℚ), (1058077/8388608:ℚ), (-13178669/16777216:ℚ)]

private def mixed_10001 : ℚ := (-45799/262144:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw30,pw44,pw57] (by decide +kernel) (gx:=gap15Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def pw281 := cornerPower qLo qHi (25013359/33554432:ℚ) (6277603065988,6277603066011) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (8236143/33554432:ℚ) (1079273825477,1079273825496) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (12735377/33554432:ℚ) (2153505133002,2153505133028) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (37596271/33554432:ℚ) (11975372526855,11975372526872) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw281,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (3650499/4194304:ℚ) (8024437582577,8024437582592) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (504771/4194304:ℚ) (348757175554,348757175565) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (1068093/4194304:ℚ) (1144067640056,1144067640076) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (4174787/4194304:ℚ) (9926348719908,9926348719912) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw290 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(439635/2097152:ℚ), (-62427/2097152:ℚ), (-3739973/4194304:ℚ)]

private def mixed_1001000 : ℚ := (128525/524288:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 2 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw289,pw43,pw265,pw290] (by decide +kernel) (gx:=gap16Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half false true

private def pw291 := cornerPower qLo qHi (15687415/16777216:ℚ) (8990192789465,8990192789474) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (3104503/16777216:ℚ) (689689945270,689689945286) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (5284105/16777216:ℚ) (1602313569959,1602313569982) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw291,pw292,pw293,pw291]⟩

private def shift_1001001 : Fin 3 → ℚ := ![(-312389/2097152:ℚ), (121187/2097152:ℚ), (-3551967/4194304:ℚ)]

private def mixed_1001001 : ℚ := (-238703/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 2 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt59 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw56,pw31,pw82] (by decide +kernel) (gx:=gap17Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw294 := cornerPower qLo qHi (31695857/33554432:ℚ) (9136425356923,9136425356932) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (2335729/33554432:ℚ) (146446638888,146446638895) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (6052879/33554432:ℚ) (662405715449,662405715464) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw294,pw295,pw296,pw294]⟩

private def pw297 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw298 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(15917/131072:ℚ), (-183247/1048576:ℚ), (-7784013/8388608:ℚ)]

private def mixed_10010100 : ℚ := (-28219/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw67,pw297,pw298] (by decide +kernel) (gx:=gap16Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw299 := cornerPower qLo qHi (31452931/33554432:ℚ) (9025688770437,9025688770446) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (4349/33554432:ℚ) (6897303,6897306) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (2101501/33554432:ℚ) (123862818821,123862818828) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (33550083/33554432:ℚ) (9997945803221,9997945803224) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw3,pw66,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (1914651/2097152:ℚ) (8656256749272,8656256749283) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (79643/2097152:ℚ) (56051704574,56051704579) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (313573/2097152:ℚ) (491976456122,491976456135) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (2045723/2097152:ℚ) (9614112970294,9614112970300) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw66,pw42,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower qLo qHi (32085815/33554432:ℚ) (9315225545645,9315225545652) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (628535/33554432:ℚ) (18285355282,18285355286) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (3565769/33554432:ℚ) (286342466064,286342466074) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw307,pw308,pw309,pw307]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(133907/262144:ℚ), (-522759/1048576:ℚ), (-8123525/8388608:ℚ)]

private def mixed_1001010100 : ℚ := (937/512:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt66 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw156,pw146,pw157] (by decide +kernel) (gx:=gap20Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw310 := cornerPower qLo qHi (32224409/33554432:ℚ) (9379080076768,9379080076775) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (281447/33554432:ℚ) (5117500952,5117500955) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (1330023/33554432:ℚ) (59986807093,59986807098) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (33272985/33554432:ℚ) (9867383448234,9867383448238) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw3,pw155,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (31626083/33554432:ℚ) (9104568228567,9104568228575) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (168803/33554432:ℚ) (2275989025,2275989028) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (2976925/33554432:ℚ) (215103749751,215103749760) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (32674659/33554432:ℚ) (9587632761979,9587632761984) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw155,pw66,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (32496119/33554432:ℚ) (9504731776841,9504731776847) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (9737/33554432:ℚ) (24744173,24744176) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (2106889/33554432:ℚ) (124366532067,124366532074) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw155,pw155,![pw318,pw319,pw320,pw318]⟩

private def shift_100101010100 : Fin 3 → ℚ := ![(38505/131072:ℚ), (-123595/262144:ℚ), (-16218671/16777216:ℚ)]

private def mixed_100101010100 : ℚ := (-49279/8192:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 2 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw170,pw77,pw81] (by decide +kernel) (gx:=gap22Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def pw321 := cornerPower qLo qHi (32392461/33554432:ℚ) (9456722558808,9456722558815) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (113395/33554432:ℚ) (1211463762,1211463765) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (1686259/33554432:ℚ) (87379611937,87379611943) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (32916749/33554432:ℚ) (9700465549452,9700465549457) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw169,pw155,![pw321,pw322,pw323,pw324]⟩

private def pw325 := cornerPower qLo qHi (33039177/33554432:ℚ) (9757711837082,9757711837087) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (515255/33554432:ℚ) (13344725529,13344725533) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (1039543/33554432:ℚ) (40591799172,40591799176) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (32514889/33554432:ℚ) (9513434696827,9513434696833) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw169,pw3,![pw325,pw326,pw327,pw328]⟩

private def gap37Cap : ℚ := 4*(pw169.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw169 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010 : Fin 3 → ℚ := ![(6597/262144:ℚ), (-34933/524288:ℚ), (-8003207/8388608:ℚ)]

private def mixed_1001010101010 : ℚ := (-87495/8192:ℚ)

private def form_1001010101010 : CornerBilinear := cornerBilinearOf 2 shift_1001010101010 mixed_1001010101010

private theorem check_1001010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010) (cross:=mixed_1001010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010) (ps:=profiles) box_1001010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt15 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw156,pw81] (by decide +kernel) (gx:=gap24Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private def pw329 := cornerPower qLo qHi (33363499/33554432:ℚ) (9909961939591,9909961939595) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (190933/33554432:ℚ) (2766731291,2766731294) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (1239509/33554432:ℚ) (53646437797,53646437802) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (32314923/33554432:ℚ) (9420869515423,9420869515430) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw155,pw3,![pw329,pw330,pw331,pw332]⟩

private def shift_1001010101011 : Fin 3 → ℚ := ![(-31089/131072:ℚ), (24559/131072:ℚ), (-15937639/16777216:ℚ)]

private def mixed_1001010101011 : ℚ := (-27583/1024:ℚ)

private def form_1001010101011 : CornerBilinear := cornerBilinearOf 2 shift_1001010101011 mixed_1001010101011

private theorem check_1001010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011) (cross:=mixed_1001010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011) (ps:=profiles) box_1001010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt73 pt71 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw77,pw81] (by decide +kernel) (gx:=gap25Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_100101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 false check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw333 := cornerPower qLo qHi (32771557/33554432:ℚ) (9632736289155,9632736289161) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (265701/33554432:ℚ) (4671199605,4671199608) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (2880027/33554432:ℚ) (204112666215,204112666224) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (31722981/33554432:ℚ) (9148820604723,9148820604732) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw66,pw155,![pw333,pw334,pw335,pw336]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(54143/65536:ℚ), (-265021/262144:ℚ), (-16497795/16777216:ℚ)]

private def mixed_100101010110 : ℚ := (92147/8192:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt71 pt68 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw67,pw81] (by decide +kernel) (gx:=gap26Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def box_1001010101110 : RayRectangle := box_100101010111.half true false

private def pw337 := cornerPower qLo qHi (16454921/16777216:ℚ) (9697239600920,9697239600925) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (60151/16777216:ℚ) (1330486855,1330486858) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (846583/16777216:ℚ) (87947566987,87947566993) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (16192777/16777216:ℚ) (9453526770053,9453526770060) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw155,pw169,![pw337,pw338,pw339,pw340]⟩

private def pw341 := cornerPower qLo qHi (16573201/16777216:ℚ) (9807951379267,9807951379271) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (58129/16777216:ℚ) (1260299880,1260299883) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (1252591/16777216:ℚ) (163639801136,163639801143) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (15786769/16777216:ℚ) (9080604566049,9080604566058) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw66,pw169,![pw341,pw342,pw343,pw344]⟩

private def shift_1001010101110 : Fin 3 → ℚ := ![(163303/262144:ℚ), (-190457/262144:ℚ), (-16348667/16777216:ℚ)]

private def mixed_1001010101110 : ℚ := (19439/4096:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt76 pt75 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw77,pw89] (by decide +kernel) (gx:=gap26Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half true true

private def box_10010101011110 : RayRectangle := box_1001010101111.half true false

private def pw345 := cornerPower qLo qHi (33118027/33554432:ℚ) (9794647202450,9794647202454) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (174261/33554432:ℚ) (2393725854,2393725857) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (1484981/33554432:ℚ) (71435620042,71435620047) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (32331595/33554432:ℚ) (9428574292553,9428574292560) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw155,pw182,![pw345,pw346,pw347,pw348]⟩

private def pw349 := cornerPower qLo qHi (16674023/16777216:ℚ) (9902687938690,9902687938694) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (27879/16777216:ℚ) (393267031,393267034) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (1151769/16777216:ℚ) (143260586742,143260586749) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (15756519/16777216:ℚ) (9053041828440,9053041828449) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw66,pw182,![pw349,pw350,pw351,pw352]⟩

private def shift_10010101011110 : Fin 3 → ℚ := ![(150405/262144:ℚ), (-41827/65536:ℚ), (-8162759/8388608:ℚ)]

private def mixed_10010101011110 : ℚ := (6541/4096:ℚ)

private def form_10010101011110 : CornerBilinear := cornerBilinearOf 2 shift_10010101011110 mixed_10010101011110

private theorem check_10010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011110) (cross:=mixed_10010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011110) (ps:=profiles) box_10010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt78 pt77 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw77,pw89] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_10010101011111 : RayRectangle := box_1001010101111.half true true

private def box_100101010111110 : RayRectangle := box_10010101011111.half false false

private def pw353 := cornerPower qLo qHi (33287831/33554432:ℚ) (9874362482935,9874362482939) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (4457/33554432:ℚ) (7170745,7170748) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (1839465/33554432:ℚ) (100292806355,100292806361) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (31977111/33554432:ℚ) (9265255003898,9265255003906) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw209,pw182,![pw353,pw354,pw355,pw356]⟩

private def pw357 := cornerPower qLo qHi (33508219/33554432:ℚ) (9978179823924,9978179823927) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (46213/33554432:ℚ) (292041723,292041726) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (1619077/33554432:ℚ) (81926571718,81926571723) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (31935355/33554432:ℚ) (9246086416768,9246086416776) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw209,pw3,![pw357,pw358,pw359,pw360]⟩

private def shift_100101010111110 : Fin 3 → ℚ := ![(7339/16384:ℚ), (-20571/16384:ℚ), (-16296843/16777216:ℚ)]

private def mixed_100101010111110 : ℚ := (6271/512:ℚ)

private def form_100101010111110 : CornerBilinear := cornerBilinearOf 2 shift_100101010111110 mixed_100101010111110

private theorem check_100101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111110) (cross:=mixed_100101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111110) (ps:=profiles) box_100101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt74 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw156,pw89] (by decide +kernel) (gx:=gap29Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_100101010111111 : RayRectangle := box_10010101011111.half false true

private theorem check_100101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111111 :=
  adaptiveCornerCheck_omitted (r:=box_100101010111111) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9207176050528,9207176050536),
    (9629511313651,9629511313660),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111 :=
  adaptiveCornerCheck_split box_10010101011111 false check_100101010111110 check_100101010111111

private theorem check_1001010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_split box_1001010101111 true check_10010101011110 check_10010101011111

private theorem check_100101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_split box_100101010111 true check_1001010101110 check_1001010101111

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 true check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw361 := cornerPower qLo qHi (32866509/33554432:ℚ) (9677009746325,9677009746330) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (1409229/33554432:ℚ) (65746682073,65746682078) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (4882227/33554432:ℚ) (471169633953,471169633966) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (30769357/33554432:ℚ) (8716768854276,8716768854288) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw42,pw66,![pw361,pw362,pw363,pw364]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(548629/1048576:ℚ), (-341785/524288:ℚ), (-16260051/16777216:ℚ)]

private def mixed_1001010110 : ℚ := (280747/65536:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt68 pt65 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw45,pw81] (by decide +kernel) (gx:=gap30Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def box_100101011100 : RayRectangle := box_10010101110.half false false

private def pw365 := cornerPower qLo qHi (32464899/33554432:ℚ) (9490262787682,9490262787689) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (1007619/33554432:ℚ) (38633870920,38633870925) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (4235261/33554432:ℚ) (376118947937,376118947948) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (31416323/33554432:ℚ) (9009044439772,9009044439781) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw222,pw66,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (33107135/33554432:ℚ) (9789542044468,9789542044472) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (601279/33554432:ℚ) (17044624503,17044624507) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (3593025/33554432:ℚ) (289819288408,289819288418) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (31009983/33554432:ℚ) (8825059216956,8825059216967) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw222,pw155,![pw369,pw370,pw371,pw372]⟩

private def shift_100101011100 : Fin 3 → ℚ := ![(29027/65536:ℚ), (-124233/262144:ℚ), (-16095939/16777216:ℚ)]

private def mixed_100101011100 : ℚ := (21753/8192:ℚ)

private def form_100101011100 : CornerBilinear := cornerBilinearOf 2 shift_100101011100 mixed_100101011100

private theorem check_100101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011100) (cross:=mixed_100101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011100) (ps:=profiles) box_100101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt75 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw146,pw89] (by decide +kernel) (gx:=gap31Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100101011101 : RayRectangle := box_10010101110.half false true

private def pw373 := cornerPower qLo qHi (33482039/33554432:ℚ) (9965826342978,9965826342982) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (976183/33554432:ℚ) (36741006101,36741006106) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (4266697/33554432:ℚ) (380553320119,380553320130) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (30336311/33554432:ℚ) (8523128790904,8523128790916) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw42,pw155,![pw373,pw374,pw375,pw376]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw77.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011101 : Fin 3 → ℚ := ![(88045/262144:ℚ), (-99033/262144:ℚ), (-15927561/16777216:ℚ)]

private def mixed_100101011101 : ℚ := (13353/8192:ℚ)

private def form_100101011101 : CornerBilinear := cornerBilinearOf 2 shift_100101011101 mixed_100101011101

private theorem check_100101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011101) (cross:=mixed_100101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011101) (ps:=profiles) box_100101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt82 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw156,pw146,pw111] (by decide +kernel) (gx:=gap38Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_split box_10010101110 false check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def box_1001010111100 : RayRectangle := box_100101011110.half false false

private def pw377 := cornerPower qLo qHi (33445003/33554432:ℚ) (9948359921569,9948359921573) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (414859/33554432:ℚ) (9465210631,9465210635) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (3255157/33554432:ℚ) (247828324105,247828324114) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (30823563/33554432:ℚ) (8741120433120,8741120433131) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw222,pw169,![pw377,pw378,pw379,pw380]⟩

private def shift_1001010111100 : Fin 3 → ℚ := ![(32833/65536:ℚ), (-186655/262144:ℚ), (-16220783/16777216:ℚ)]

private def mixed_1001010111100 : ℚ := (36977/8192:ℚ)

private def form_1001010111100 : CornerBilinear := cornerBilinearOf 2 shift_1001010111100 mixed_1001010111100

private theorem check_1001010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111100) (cross:=mixed_1001010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111100) (ps:=profiles) box_1001010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt84 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw67,pw89] (by decide +kernel) (gx:=gap31Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1001010111101 : RayRectangle := box_100101011110.half false true

private theorem check_1001010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111101 :=
  adaptiveCornerCheck_omitted (r:=box_1001010111101) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9344872755736,9344872755750),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_split box_100101011110 false check_1001010111100 check_1001010111101

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_omitted (r:=box_100101011111) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9248618931175,9248618931191),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 true check_100101011110 check_100101011111

private theorem check_1001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 true check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 true check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def box_100101100 : RayRectangle := box_10010110.half false false

private def pw381 := cornerPower qLo qHi (15215989/16777216:ℚ) (8565768834872,8565768834884) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (2633077/16777216:ℚ) (531231557101,531231557115) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (4706955/16777216:ℚ) (1333928763134,1333928763155) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (16264565/16777216:ℚ) (9520039656505,9520039656511) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw231,pw15,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (16291759/16777216:ℚ) (9545280314279,9545280314285) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1611695/16777216:ℚ) (244005968190,244005968199) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (3631185/16777216:ℚ) (884139034868,884139034886) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (15243183/16777216:ℚ) (8590045283183,8590045283194) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw231,pw42,![pw385,pw386,pw387,pw388]⟩

private def shift_100101100 : Fin 3 → ℚ := ![(62655/131072:ℚ), (-1075363/2097152:ℚ), (-8157917/8388608:ℚ)]

private def mixed_100101100 : ℚ := (340325/131072:ℚ)

private def form_100101100 : CornerBilinear := cornerBilinearOf 2 shift_100101100 mixed_100101100

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101100) (cross:=mixed_100101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101100) (ps:=profiles) box_100101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw45,pw297,pw81] (by decide +kernel) (gx:=gap32Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100101101 : RayRectangle := box_10010110.half false true

private def box_1001011010 : RayRectangle := box_100101101.half true false

private def pw389 := cornerPower qLo qHi (15746789/16777216:ℚ) (9044182768748,9044182768757) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (2115301/16777216:ℚ) (375463381124,375463381135) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (4176155/16777216:ℚ) (1103500509929,1103500509948) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw231,pw231,![pw389,pw390,pw391,pw389]⟩

private def pw392 := cornerPower qLo qHi (32421825/33554432:ℚ) (9470313390300,9470313390306) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (5158849/33554432:ℚ) (514177572792,514177572806) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (9521215/33554432:ℚ) (1358108120268,1358108120289) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (30324673/33554432:ℚ) (8517946940251,8517946940263) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw15,pw231,![pw392,pw393,pw394,pw395]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011010 : Fin 3 → ℚ := ![(10259/65536:ℚ), (-56839/1048576:ℚ), (-7623933/8388608:ℚ)]

private def mixed_1001011010 : ℚ := (14605/65536:ℚ)

private def form_1001011010 : CornerBilinear := cornerBilinearOf 2 shift_1001011010 mixed_1001011010

private theorem check_1001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011010) (cross:=mixed_1001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011010) (ps:=profiles) box_1001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt89 pt64 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw45,pw134,pw81] (by decide +kernel) (gx:=gap39Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1001011011 : RayRectangle := box_100101101.half true true

private def box_10010110110 : RayRectangle := box_1001011011.half true false

private def pw396 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (16017263/16777216:ℚ) (9291635956077,9291635956085) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (1861487/16777216:ℚ) (306607577313,306607577323) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (3905681/16777216:ℚ) (992389319867,992389319885) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (15492975/16777216:ℚ) (8814221330109,8814221330120) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw231,pw396,![pw397,pw398,pw399,pw400]⟩

private def pw401 := cornerPower qLo qHi (32953633/33554432:ℚ) (9717699106795,9717699106800) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (4642081/33554432:ℚ) (434968980968,434968980981) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (8989407/33554432:ℚ) (1239856937712,1239856937732) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (29807905/33554432:ℚ) (8289029850997,8289029851011) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw15,pw396,![pw401,pw402,pw403,pw404]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw146.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010110110 : Fin 3 → ℚ := ![(175169/1048576:ℚ), (-2755/32768:ℚ), (-15341829/16777216:ℚ)]

private def mixed_10010110110 : ℚ := (2285/8192:ℚ)

private def form_10010110110 : CornerBilinear := cornerBilinearOf 2 shift_10010110110 mixed_10010110110

private theorem check_10010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110110) (cross:=mixed_10010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110110) (ps:=profiles) box_10010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt91 pt90 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw146,pw56,pw89] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_10010110111 : RayRectangle := box_1001011011.half true true

private def box_100101101110 : RayRectangle := box_10010110111.half false false

private def pw405 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (16246185/16777216:ℚ) (9502993863383,9502993863389) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (2090409/16777216:ℚ) (368484683029,368484683040) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (4201047/16777216:ℚ) (1113943636771,1113943636790) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (15197609/16777216:ℚ) (8549375127679,8549375127691) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw405,pw396,![pw406,pw407,pw408,pw409]⟩

private def pw410 := cornerPower qLo qHi (33035571/33554432:ℚ) (9756023925794,9756023925798) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (3675443/33554432:ℚ) (300426542290,300426542300) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (7858893/33554432:ℚ) (1001977205420,1001977205439) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (29889843/33554432:ℚ) (8325172959171,8325172959184) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw405,pw42,![pw410,pw411,pw412,pw413]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw45.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (-5/32:ℚ) (-1/8:ℚ) pw67.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-5/32:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101101110 : Fin 3 → ℚ := ![(95399/524288:ℚ), (-29725/262144:ℚ), (-1928617/2097152:ℚ)]

private def mixed_100101101110 : ℚ := (5791/16384:ℚ)

private def form_100101101110 : CornerBilinear := cornerBilinearOf 2 shift_100101101110 mixed_100101101110

private theorem check_100101101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101110) (cross:=mixed_100101101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101110) (ps:=profiles) box_100101101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt88 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw67,pw297,pw111] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_100101101111 : RayRectangle := box_10010110111.half false true

private theorem check_100101101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101111 :=
  adaptiveCornerCheck_omitted (r:=box_100101101111) (main:=2) ![⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110111 :=
  adaptiveCornerCheck_split box_10010110111 false check_100101101110 check_100101101111

private theorem check_1001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011011 :=
  adaptiveCornerCheck_split box_1001011011 true check_10010110110 check_10010110111

private theorem check_100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101 :=
  adaptiveCornerCheck_split box_100101101 true check_1001011010 check_1001011011

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_split box_10010110 false check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def box_10010111000 : RayRectangle := box_1001011100.half true false

private def pw414 := cornerPower qLo qHi (32272923/33554432:ℚ) (9401469995124,9401469995131) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (1864219/33554432:ℚ) (102440367280,102440367287) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (5475813/33554432:ℚ) (565141226075,565141226089) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (31224347/33554432:ℚ) (8921945723904,8921945723914) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw42,pw222,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (33141871/33554432:ℚ) (9805826483651,9805826483655) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (2733167/33554432:ℚ) (187863815536,187863815544) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (6704017/33554432:ℚ) (778849945425,778849945442) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (29996143/33554432:ℚ) (8372148649843,8372148649856) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw231,pw222,![pw418,pw419,pw420,pw421]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw77.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw77 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111000 : Fin 3 → ℚ := ![(235767/1048576:ℚ), (-22551/131072:ℚ), (-15601287/16777216:ℚ)]

private def mixed_10010111000 : ℚ := (18713/32768:ℚ)

private def form_10010111000 : CornerBilinear := cornerBilinearOf 2 shift_10010111000 mixed_10010111000

private theorem check_10010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111000) (cross:=mixed_10010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111000) (ps:=profiles) box_10010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt95 pt88 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw67,pw55,pw89] (by decide +kernel) (gx:=gap32Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_10010111001 : RayRectangle := box_1001011100.half true true

private def box_100101110010 : RayRectangle := box_10010111001.half false false

private def pw422 := cornerPower qLo qHi (32703295/33554432:ℚ) (9600953950273,9600953950278) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (2294591/33554432:ℚ) (142379672023,142379672030) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (6094017/33554432:ℚ) (669555383566,669555383582) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (30606143/33554432:ℚ) (8643597902409,8643597902420) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw396,pw222,![pw422,pw423,pw424,pw425]⟩

private def pw426 := cornerPower qLo qHi (33283377/33554432:ℚ) (9872268487283,9872268487287) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (1826097/33554432:ℚ) (99140047013,99140047020) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (5513935/33554432:ℚ) (571389867771,571389867785) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (30137649/33554432:ℚ) (8434833672385,8434833672398) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw396,pw66,![pw426,pw427,pw428,pw429]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw67.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw156.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110010 : Fin 3 → ℚ := ![(33607/131072:ℚ), (-61657/262144:ℚ), (-15717025/16777216:ℚ)]

private def mixed_100101110010 : ℚ := (211/256:ℚ)

private def form_100101110010 : CornerBilinear := cornerBilinearOf 2 shift_100101110010 mixed_100101110010

private theorem check_100101110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110010) (cross:=mixed_100101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110010) (ps:=profiles) box_100101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt82 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw77,pw45,pw111] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_100101110011 : RayRectangle := box_10010111001.half false true

private theorem check_100101110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110011 :=
  adaptiveCornerCheck_omitted (r:=box_100101110011) (main:=2) ![⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111001 :=
  adaptiveCornerCheck_split box_10010111001 false check_100101110010 check_100101110011

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_split box_1001011100 true check_10010111000 check_10010111001

private def box_1001011101 : RayRectangle := box_100101110.half false true

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_omitted (r:=box_1001011101) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_omitted (r:=box_100101111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 true check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def box_1001100 : RayRectangle := box_100110.half false false

private def box_10011000 : RayRectangle := box_1001100.half true false

private def pw430 := cornerPower qLo qHi (29143803/33554432:ℚ) (7998240884447,7998240884462) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (8172283/33554432:ℚ) (1066040511935,1066040511954) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (12799237/33554432:ℚ) (2170645418267,2170645418292) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (33338107/33554432:ℚ) (9898010517027,9898010517031) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw15,pw240,![pw430,pw431,pw432,pw433]⟩

private def pw434 := cornerPower qLo qHi (3663249/4194304:ℚ) (8068904267711,8068904267726) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (1566097/4194304:ℚ) (2098397051189,2098397051214) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (2103919/4194304:ℚ) (3350397044871,3350397044898) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (4187537/4194304:ℚ) (9974440624810,9974440624813) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw240,pw7,![pw434,pw435,pw436,pw437]⟩

private def pw438 := cornerPower qLo qHi (7817459/8388608:ℚ) (8942555656406,8942555656416) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (2574579/8388608:ℚ) (1537942531043,1537942531066) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (3716877/8388608:ℚ) (2752309029415,2752309029442) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw240,pw240,![pw438,pw439,pw440,pw438]⟩

private def shift_10011000 : Fin 3 → ℚ := ![(337257/1048576:ℚ), (-570087/2097152:ℚ), (-8058119/8388608:ℚ)]

private def mixed_10011000 : ℚ := (234465/262144:ℚ)

private def form_10011000 : CornerBilinear := cornerBilinearOf 2 shift_10011000 mixed_10011000

private theorem check_10011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011000) (cross:=mixed_10011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011000) (ps:=profiles) box_10011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt99 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw18,pw128,pw103] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_10011001 : RayRectangle := box_1001100.half true true

private def pw441 := cornerPower qLo qHi (33279587/33554432:ℚ) (9870486792491,9870486792495) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (8113763/33554432:ℚ) (1053966762005,1053966762024) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (12857757/33554432:ℚ) (2186396418126,2186396418152) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (29085283/33554432:ℚ) (7972800928123,7972800928139) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw240,pw15,![pw441,pw442,pw443,pw444]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011001 : Fin 3 → ℚ := ![(634947/2097152:ℚ), (-576427/2097152:ℚ), (-8067629/8388608:ℚ)]

private def mixed_10011001 : ℚ := (55319/65536:ℚ)

private def form_10011001 : CornerBilinear := cornerBilinearOf 2 shift_10011001 mixed_10011001

private theorem check_10011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011001) (cross:=mixed_10011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011001) (ps:=profiles) box_10011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt64 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw56,pw31,pw81] (by decide +kernel) (gx:=gap34Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_split box_1001100 true check_10011000 check_10011001

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw445 := cornerPower qLo qHi (33214369/33554432:ℚ) (9839846137431,9839846137435) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (12242849/33554432:ℚ) (2023003308426,2023003308450) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (17117279/33554432:ℚ) (3441053537029,3441053537057) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (29020065/33554432:ℚ) (7944484459660,7944484459676) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw7,pw240,![pw445,pw446,pw447,pw448]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw18.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw449 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_10011010 : Fin 3 → ℚ := ![(98973/1048576:ℚ), (87981/2097152:ℚ), (-7343267/8388608:ℚ)]

private def mixed_10011010 : ℚ := (15109/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt101 pt61 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw449,pw273,pw81] (by decide +kernel) (gx:=gap47Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half true false

private def box_1001101100 : RayRectangle := box_100110110.half false false

private def pw450 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (16134173/16777216:ℚ) (9399356801210,9399356801217) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (4599837/16777216:ℚ) (1286135748406,1286135748426) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (6934499/16777216:ℚ) (2465143872911,2465143872937) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (15085597/16777216:ℚ) (8449718893136,8449718893148) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw240,pw450,![pw451,pw452,pw453,pw454]⟩

private def pw455 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (32241113/33554432:ℚ) (9386786992140,9386786992147) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (11269593/33554432:ℚ) (1774102623001,1774102623024) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (15993383/33554432:ℚ) (3089896443818,3089896443846) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (30143961/33554432:ℚ) (8437633812326,8437633812338) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw455,pw240,![pw456,pw457,pw458,pw459]⟩

private def pw460 := cornerPower qLo qHi (16617133/16777216:ℚ) (9849190398694,9849190398698) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (5082797/16777216:ℚ) (1506646250443,1506646250465) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (7500115/16777216:ℚ) (2791352820932,2791352820959) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (14519981/16777216:ℚ) (7953119433062,7953119433077) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw455,pw450,![pw460,pw461,pw462,pw463]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw18.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw56.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101100 : Fin 3 → ℚ := ![(109441/1048576:ℚ), (4481/262144:ℚ), (-7424435/8388608:ℚ)]

private def mixed_1001101100 : ℚ := (5357/65536:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt104 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw134,pw16,pw111] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half false true

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_omitted (r:=box_1001101101) (main:=2) ![⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 false check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half true true

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_omitted (r:=box_100110111) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 true check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def box_1001110000 : RayRectangle := box_100111000.half false false

private def pw464 := cornerPower qLo qHi (32324527/33554432:ℚ) (9425307612056,9425307612063) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (7158703/33554432:ℚ) (864219412019,864219412036) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (11715665/33554432:ℚ) (1886683998067,1886683998091) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (30227375/33554432:ℚ) (8474670276064,8474670276076) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw450,pw15,![pw464,pw465,pw466,pw467]⟩

private def pw468 := cornerPower qLo qHi (16679913/16777216:ℚ) (9908232814826,9908232814830) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (3048425/16777216:ℚ) (670048793006,670048793021) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (5340183/16777216:ℚ) (1629348893303,1629348893326) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (14582761/16777216:ℚ) (8007690229673,8007690229688) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw450,pw231,![pw468,pw469,pw470,pw471]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw43.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110000 : Fin 3 → ℚ := ![(145663/1048576:ℚ), (-45203/1048576:ℚ), (-7586971/8388608:ℚ)]

private def mixed_1001110000 : ℚ := (731/4096:ℚ)

private def form_1001110000 : CornerBilinear := cornerBilinearOf 2 shift_1001110000 mixed_1001110000

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110000) (cross:=mixed_1001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110000) (ps:=profiles) box_1001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt90 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw55,pw18,pw111] (by decide +kernel) (gx:=gap50Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1001110001 : RayRectangle := box_100111000.half false true

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_omitted (r:=box_1001110001) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_omitted (r:=box_100111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 true check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half false true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011101) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 false check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half true true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted (r:=box_1001111) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 true check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw472 := cornerPower qLo qHi (13577993/16777216:ℚ) (7151000452770,7151000452789) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (9383689/16777216:ℚ) (3981443826919,3981443826946) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (11587831/16777216:ℚ) (5562479248320,5562479248345) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (17772297/16777216:ℚ) (10956240902358,10956240902368) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw7,pw93,![pw472,pw473,pw474,pw475]⟩

private def pw476 := cornerPower qLo qHi (13866269/16777216:ℚ) (7393125317821,7393125317839) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (15493859/16777216:ℚ) (8815018457322,8815018457333) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (18060573/16777216:ℚ) (11239247409612,11239247409624) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw93,pw0,![pw476,pw476,pw477,pw478]⟩

private def pw479 := cornerPower qLo qHi (15709365/16777216:ℚ) (9010138467147,9010138467157) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (11515061/16777216:ℚ) (5507215733748,5507215733773) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (13650763/16777216:ℚ) (7211839488704,7211839488723) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw93,pw93,![pw479,pw480,pw481,pw479]⟩

private def shift_101000 : Fin 3 → ℚ := ![(733985/4194304:ℚ), (-294313/4194304:ℚ), (-15319133/16777216:ℚ)]

private def mixed_101000 : ℚ := (267475/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt109 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw54,pw111,pw290] (by decide +kernel) (gx:=gap11Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw482 := cornerPower qLo qHi (29441161/33554432:ℚ) (8127970508748,8127970508762) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (21052553/33554432:ℚ) (4776745166343,4776745166370) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (25084791/33554432:ℚ) (6306040872099,6306040872122) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (33635465/33554432:ℚ) (10038303420994,10038303420997) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw112,pw93,![pw482,pw483,pw484,pw485]⟩

private def pw486 := cornerPower qLo qHi (16614497/16777216:ℚ) (9846714181791,9846714181795) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (8225889/16777216:ℚ) (3231434679240,3231434679268) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (10648479/16777216:ℚ) (4864936554436,4864936554463) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (14517345/16777216:ℚ) (7950831133948,7950831133963) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw112,pw7,![pw486,pw487,pw488,pw489]⟩

private def shift_1010010 : Fin 3 → ℚ := ![(388711/1048576:ℚ), (-300651/1048576:ℚ), (-8714397/8388608:ℚ)]

private def mixed_1010010 : ℚ := (321815/524288:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt61 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw17,pw101,pw103] (by decide +kernel) (gx:=gap36Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def pw490 := cornerPower qLo qHi (15660899/16777216:ℚ) (8966119811713,8966119811723) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (9369443/16777216:ℚ) (3971867785999,3971867786026) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (11602077/16777216:ℚ) (5573321869614,5573321869639) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw112,pw112,![pw490,pw491,pw492,pw490]⟩

private def pw493 := cornerPower qLo qHi (4161857/4194304:ℚ) (9877665537083,9877665537086) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (2588993/4194304:ℚ) (4654835600548,4654835600575) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (3178175/4194304:ℚ) (6442291820754,6442291820776) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (3637569/4194304:ℚ) (7979435820565,7979435820580) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw93,pw112,![pw493,pw494,pw495,pw496]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw120.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110 : Fin 3 → ℚ := ![(146649/2097152:ℚ), (24245/262144:ℚ), (-3548813/4194304:ℚ)]

private def mixed_10100110 : ℚ := (4511/262144:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt114 pt111 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw133,pw54,pw157] (by decide +kernel) (gx:=gap51Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def pw497 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (8067979/8388608:ℚ) (9401005049718,9401005049725) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (4397963/8388608:ℚ) (3593484408403,3593484408431) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (5563509/8388608:ℚ) (5215981419909,5215981419935) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (7543691/8388608:ℚ) (8451303611172,8451303611184) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw112,pw497,![pw498,pw499,pw500,pw501]⟩

private def pw502 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (32308171/33554432:ℚ) (9417749816047,9417749816054) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (19725259/33554432:ℚ) (4308301381571,4308301381598) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (24314933/33554432:ℚ) (6002062237464,6002062237488) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (30211019/33554432:ℚ) (8467403366976,8467403366988) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw502,pw112,![pw503,pw504,pw505,pw506]⟩

private def pw507 := cornerPower qLo qHi (33256663/33554432:ℚ) (9859712654824,9859712654828) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (18576599/33554432:ℚ) (3917486316141,3917486316169) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (23366441/33554432:ℚ) (5635228580383,5635228580407) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (29062359/33554432:ℚ) (7962843506875,7962843506891) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw502,pw497,![pw507,pw508,pw509,pw510]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw120.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap53Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw32.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011100 : Fin 3 → ℚ := ![(78463/1048576:ℚ), (41099/524288:ℚ), (-1793079/2097152:ℚ)]

private def mixed_1010011100 : ℚ := (813/32768:ℚ)

private def form_1010011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011100 mixed_1010011100

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100) (cross:=mixed_1010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100) (ps:=profiles) box_1010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt116 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw273,pw101,pw111] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_1010011101 : RayRectangle := box_101001110.half true true

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_omitted (r:=box_1010011101) (main:=2) ![⟨(5129342821721,5129342821747),
    (7596218781107,7596218781148),
    (8031758343689,8031758343724)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 true check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half false true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted (r:=box_101001111) (main:=2) ![⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 false check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 true check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 false check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def pw511 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (14856717/16777216:ℚ) (8247430475276,8247430475289) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (16600563/16777216:ℚ) (9833628619872,9833628619876) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (16953869/16777216:ℚ) (10167399281901,10167399281906) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw511,pw0,![pw512,pw512,pw513,pw514]⟩

private def pw515 := cornerPower qLo qHi (33396759/33554432:ℚ) (9925624697126,9925624697129) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (25008151/33554432:ℚ) (6275531564004,6275531564027) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (29517801/33554432:ℚ) (8161531292217,8161531292231) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (29202455/33554432:ℚ) (8023768224426,8023768224441) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw511,pw93,![pw515,pw516,pw517,pw518]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw101.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100 : Fin 3 → ℚ := ![(31931/524288:ℚ), (245455/2097152:ℚ), (-6941761/8388608:ℚ)]

private def mixed_1010100 : ℚ := (2867/524288:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt111 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw68,pw81,pw298] (by decide +kernel) (gx:=gap54Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half false false

private def pw519 := cornerPower qLo qHi (15772627/16777216:ℚ) (9067715023154,9067715023163) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (13675475/16777216:ℚ) (7232543087540,7232543087559) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (15684653/16777216:ℚ) (8987684151908,8987684151918) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw511,pw511,![pw519,pw520,pw521,pw519]⟩

private def pw522 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (15351941/16777216:ℚ) (8687388221300,8687388221311) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (17153915/16777216:ℚ) (10358201627729,10358201627735) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (16400517/16777216:ℚ) (9646472567812,9646472567818) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw522,pw0,![pw523,pw523,pw524,pw525]⟩

private def pw526 := cornerPower qLo qHi (16267695/16777216:ℚ) (9522943572691,9522943572697) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (14170543/16777216:ℚ) (7651900341486,7651900341503) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (16238161/16777216:ℚ) (9495555862588,9495555862594) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (15219119/16777216:ℚ) (8568561736383,8568561736395) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw522,pw511,![pw526,pw527,pw528,pw529]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw289.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw289 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw289.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw289 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100 : Fin 3 → ℚ := ![(3789/65536:ℚ), (65241/524288:ℚ), (-6879725/8388608:ℚ)]

private def mixed_101010100 : ℚ := (39/16384:ℚ)

private def form_101010100 : CornerBilinear := cornerBilinearOf 2 shift_101010100 mixed_101010100

private theorem check_101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100) (cross:=mixed_101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100) (ps:=profiles) box_101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt121 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw111,pw157,pw157] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def pw530 := cornerPower qLo qHi (15808655/16777216:ℚ) (9100565595022,9100565595031) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (14760079/16777216:ℚ) (8162564235239,8162564235253) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (16697201/16777216:ℚ) (9924514441107,9924514441110) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw522,pw522,![pw530,pw531,pw532,pw530]⟩

private def pw533 := cornerPower qLo qHi (15847165/16777216:ℚ) (9135727726004,9135727726012) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (17707267/16777216:ℚ) (10892768419664,10892768419673) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw533,pw533,pw534,pw533]⟩

private def pw535 := cornerPower qLo qHi (16303843/16777216:ℚ) (9556504235609,9556504235615) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (15255267/16777216:ℚ) (8600840967394,8600840967406) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (17250589/16777216:ℚ) (10450877034811,10450877034817) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw0,pw522,![pw535,pw536,pw537,pw536]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw111.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap58Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw111.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101010 : Fin 3 → ℚ := ![(3705/65536:ℚ), (33517/262144:ℚ), (-6851037/8388608:ℚ)]

private def mixed_1010101010 : ℚ := (9/8192:ℚ)

private def form_1010101010 : CornerBilinear := cornerBilinearOf 2 shift_1010101010 mixed_1010101010

private theorem check_1010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101010) (cross:=mixed_1010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101010) (ps:=profiles) box_1010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt124 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw89,pw103,pw81] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_1010101011 : RayRectangle := box_101010101.half true true

private def pw538 := cornerPower qLo qHi (33525545/33554432:ℚ) (9986358498957,9986358498961) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (29331241/33554432:ℚ) (8079925514358,8079925514373) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (33583319/33554432:ℚ) (10013648372549,10013648372552) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw0,pw511,![pw538,pw539,pw540,pw539]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw289.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw289 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101011 : Fin 3 → ℚ := ![(61515/1048576:ℚ), (127181/1048576:ℚ), (-13805379/16777216:ℚ)]

private def mixed_1010101011 : ℚ := (221/65536:ℚ)

private def form_1010101011 : CornerBilinear := cornerBilinearOf 2 shift_1010101011 mixed_1010101011

private theorem check_1010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101011) (cross:=mixed_1010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101011) (ps:=profiles) box_1010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt123 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw111,pw157,pw89] (by decide +kernel) (gx:=gap57Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private theorem check_101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101 :=
  adaptiveCornerCheck_split box_101010101 true check_1010101010 check_1010101011

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_split box_10101010 false check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def pw541 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (16234243/16777216:ℚ) (9491924778364,9491924778371) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (13088515/16777216:ℚ) (6746744332969,6746744332989) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (15223037/16777216:ℚ) (8572058244484,8572058244496) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (15185667/16777216:ℚ) (8538729890791,8538729890804) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw511,pw541,![pw542,pw543,pw544,pw545]⟩

private def pw546 := cornerPower qLo qHi (8364555/8388608:ℚ) (9954591848083,9954591848087) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (6791691/8388608:ℚ) (7155499378347,7155499378366) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (7888373/8388608:ℚ) (9071468534930,9071468534939) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (7315979/8388608:ℚ) (8050550335361,8050550335376) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw522,pw541,![pw546,pw547,pw548,pw549]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw44.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100 : Fin 3 → ℚ := ![(16017/262144:ℚ), (29929/262144:ℚ), (-6955087/8388608:ℚ)]

private def mixed_1010101100 : ℚ := (201/32768:ℚ)

private def form_1010101100 : CornerBilinear := cornerBilinearOf 2 shift_1010101100 mixed_1010101100

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100) (cross:=mixed_1010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100) (ps:=profiles) box_1010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt128 pt123 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw289,pw89,pw89] (by decide +kernel) (gx:=gap55Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_1010101101 : RayRectangle := box_101010110.half true true

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_omitted (r:=box_1010101101) (main:=2) ![⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted (r:=box_101010111) (main:=2) ![⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half true false

private def box_10101100 : RayRectangle := box_1010110.half false false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def pw550 := cornerPower qLo qHi (32353891/33554432:ℚ) (9438881770708,9438881770715) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (21868131/33554432:ℚ) (5073350722895,5073350722921) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (26366365/33554432:ℚ) (6824251280403,6824251280423) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (30256739/33554432:ℚ) (8487722362582,8487722362594) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw93,pw502,![pw550,pw551,pw552,pw553]⟩

private def pw554 := cornerPower qLo qHi (32407693/33554432:ℚ) (9463771637329,9463771637336) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (24019085/33554432:ℚ) (5886726436487,5886726436511) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (28409715/33554432:ℚ) (7681289480199,7681289480215) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (30310541/33554432:ℚ) (8511656193228,8511656193240) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw541,pw93,![pw554,pw555,pw556,pw557]⟩

private def pw558 := cornerPower qLo qHi (33341971/33554432:ℚ) (9899828868388,9899828868392) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (22856211/33554432:ℚ) (5441446827731,5441446827756) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (27475437/33554432:ℚ) (7284787397854,7284787397873) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (29147667/33554432:ℚ) (7999921704446,7999921704461) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw541,pw502,![pw558,pw559,pw560,pw561]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw101.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap62Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw133.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw133 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000 : Fin 3 → ℚ := ![(70209/1048576:ℚ), (102819/1048576:ℚ), (-7061521/8388608:ℚ)]

private def mixed_1010110000 : ℚ := (883/65536:ℚ)

private def form_1010110000 : CornerBilinear := cornerBilinearOf 2 shift_1010110000 mixed_1010110000

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000) (cross:=mixed_1010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000) (ps:=profiles) box_1010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt130 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw30,pw289,pw111] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_1010110001 : RayRectangle := box_101011000.half true true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted (r:=box_1010110001) (main:=2) ![⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted (r:=box_101011001) (main:=2) ![⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half false true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101101) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 false check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half true true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 true check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half false false

private def box_1011000000 : RayRectangle := box_101100000.half true false

private def pw562 := cornerPower qLo qHi (32235551/33554432:ℚ) (9384220529190,9384220529197) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (13361183/33554432:ℚ) (2323622664776,2323622664802) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (18096097/33554432:ℚ) (3758102048856,3758102048884) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (30138399/33554432:ℚ) (8435166370675,8435166370688) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw7,pw455,![pw562,pw563,pw564,pw565]⟩

private def pw566 := cornerPower qLo qHi (16123457/16777216:ℚ) (9389464012336,9389464012343) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (7734849/16777216:ℚ) (2931080463948,2931080463975) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (10090943/16777216:ℚ) (4467443543157,4467443543184) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (15074881/16777216:ℚ) (8440207564073,8440207564086) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw497,pw7,![pw566,pw567,pw568,pw569]⟩

private def pw570 := cornerPower qLo qHi (8303487/8388608:ℚ) (9839648457865,9839648457869) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (3584895/8388608:ℚ) (2599025320444,2599025320470) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (4803713/8388608:ℚ) (4132950608052,4132950608080) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (7254911/8388608:ℚ) (7944301789932,7944301789947) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw497,pw455,![pw570,pw571,pw572,pw573]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap64Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw449.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw449 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000000 : Fin 3 → ℚ := ![(11295/131072:ℚ), (55595/1048576:ℚ), (-7291013/8388608:ℚ)]

private def mixed_1011000000 : ℚ := (2883/65536:ℚ)

private def form_1011000000 : CornerBilinear := cornerBilinearOf 2 shift_1011000000 mixed_1011000000

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000000) (cross:=mixed_1011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000000) (ps:=profiles) box_1011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt133 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw31,pw120,pw111] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_1011000001 : RayRectangle := box_101100000.half true true

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_omitted (r:=box_1011000001) (main:=2) ![⟨(3669518874201,3669518874229),
    (6666666666663,6666666666715),
    (7142184228789,7142184228836)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted (r:=box_101100001) (main:=2) ![⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 false check_101100000 check_101100001

private def box_10110001 : RayRectangle := box_1011000.half false true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted (r:=box_10110001) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 false check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half true true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted (r:=box_1011001) (main:=2) ![⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 true check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half false true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted (r:=box_101101) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half true true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted (r:=box_10111) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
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

private def box_110000000000000 : RayRectangle := box_11000000000000.half false false

private def pw574 := cornerPower qLo qHi (32916037/33554432:ℚ) (9700132988022,9700132988027) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (638395/33554432:ℚ) (18742079088,18742079092) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (900539/33554432:ℚ) (32331946070,32331946074) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (32653893/33554432:ℚ) (9577976891636,9577976891642) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw182,pw3,![pw574,pw575,pw576,pw577]⟩

private def pw578 := cornerPower qLo qHi (16585559/16777216:ℚ) (9819545392327,9819545392331) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (453801/16777216:ℚ) (32734785110,32734785114) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (322729/16777216:ℚ) (19071793116,19071793120) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (16192343/16777216:ℚ) (9453125184723,9453125184729) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw182,pw169,![pw578,pw579,pw580,pw581]⟩

private def gap65Cap : ℚ := 4*(pw207.cert.values.hi)

private theorem gap65 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_uniform pw207 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000000 : Fin 3 → ℚ := ![(-1335/131072:ℚ), (9749/65536:ℚ), (-8003207/8388608:ℚ)]

private def mixed_110000000000000 : ℚ := (-31933/2048:ℚ)

private def form_110000000000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000000 mixed_110000000000000

private theorem check_110000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000) (cross:=mixed_110000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000) (ps:=profiles) box_110000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt40 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw156,pw170,pw81] (by decide +kernel) (gx:=gap65Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def box_1100000000000010 : RayRectangle := box_110000000000001.half true false

private def pw582 := cornerPower qLo qHi (8260239/8388608:ℚ) (9758544598406,9758544598411) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (193905/8388608:ℚ) (25517694758,25517694762) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (8129167/8388608:ℚ) (9514259702538,9514259702544) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw182,pw182,![pw582,pw583,pw583,pw584]⟩

private def pw585 := cornerPower qLo qHi (8293349/8388608:ℚ) (9820614232348,9820614232352) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (160795/8388608:ℚ) (18965220040,18965220044) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (226331/8388608:ℚ) (32604658020,32604658025) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (8096741/8388608:ℚ) (9454179128308,9454179128314) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw169,pw182,![pw585,pw586,pw587,pw588]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw208.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw208 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000010 : Fin 3 → ℚ := ![(1983/32768:ℚ), (15453/131072:ℚ), (-16015681/16777216:ℚ)]

private def mixed_1100000000000010 : ℚ := (-2325/256:ℚ)

private def form_1100000000000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000010 mixed_1100000000000010

private theorem check_1100000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000010) (cross:=mixed_1100000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000010) (ps:=profiles) box_1100000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt138 pt73 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw81] (by decide +kernel) (gx:=gap66Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_1100000000000011 : RayRectangle := box_110000000000001.half true true

private def pw589 := cornerPower qLo qHi (33422041/33554432:ℚ) (9937536570934,9937536570937) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (656679/33554432:ℚ) (19599960385,19599960389) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (32373465/33554432:ℚ) (9447934289583,9447934289589) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw169,pw169,![pw589,pw590,pw590,pw591]⟩

private def shift_1100000000000011 : Fin 3 → ℚ := ![(117115/131072:ℚ), (119393/131072:ℚ), (-16119621/16777216:ℚ)]

private def mixed_1100000000000011 : ℚ := (-118483/1024:ℚ)

private def form_1100000000000011 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000011 mixed_1100000000000011

private theorem check_1100000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000011) (cross:=mixed_1100000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000011) (ps:=profiles) box_1100000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt137 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw81] (by decide +kernel) (gx:=gap66Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private theorem check_110000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_split box_110000000000001 true check_1100000000000010 check_1100000000000011

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def box_110000000000010 : RayRectangle := box_11000000000001.half false false

private def box_1100000000000100 : RayRectangle := box_110000000000010.half false false

private def pw592 := cornerPower qLo qHi (33082943/33554432:ℚ) (9778206596071,9778206596076) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (995777/33554432:ℚ) (37916707590,37916707595) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (602561/33554432:ℚ) (17102259873,17102259876) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (32427583/33554432:ℚ) (9472979267272,9472979267279) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw207,pw169,![pw592,pw593,pw594,pw595]⟩

private def pw596 := cornerPower qLo qHi (8348463/8388608:ℚ) (9924255372263,9924255372267) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (302289/8388608:ℚ) (51579252585,51579252590) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (72913/8388608:ℚ) (5414703287,5414703291) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (8053551/8388608:ℚ) (9374372829052,9374372829059) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw207,pw155,![pw596,pw597,pw598,pw599]⟩

private def pw600 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap67Cap : ℚ := 4*(pw600.cert.values.hi)

private theorem gap67 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_uniform pw600 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000100 : Fin 3 → ℚ := ![(147/8192:ℚ), (-1155/8192:ℚ), (-7965229/8388608:ℚ)]

private def mixed_1100000000000100 : ℚ := (-11805/1024:ℚ)

private def form_1100000000000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000100 mixed_1100000000000100

private theorem check_1100000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000100) (cross:=mixed_1100000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000100) (ps:=profiles) box_1100000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw156,pw170,pw89] (by decide +kernel) (gx:=gap67Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1100000000000101 : RayRectangle := box_110000000000010.half false true

private def pw601 := cornerPower qLo qHi (1046223/1048576:ℚ) (9964456860655,9964456860658) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (35121/1048576:ℚ) (45933331333,45933331337) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (10545/1048576:ℚ) (6822646658,6822646661) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (1005263/1048576:ℚ) (9353262992804,9353262992811) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw182,pw155,![pw601,pw602,pw603,pw604]⟩

private def pw605 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap68Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw605.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw605 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000101 : Fin 3 → ℚ := ![(-12765/32768:ℚ), (-6457/32768:ℚ), (-1987969/2097152:ℚ)]

private def mixed_1100000000000101 : ℚ := (2891/1024:ℚ)

private def form_1100000000000101 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000101 mixed_1100000000000101

private theorem check_1100000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000101) (cross:=mixed_1100000000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000101) (ps:=profiles) box_1100000000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt142 pt137 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw156,pw170,pw89] (by decide +kernel) (gx:=gap68Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_110000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010 :=
  adaptiveCornerCheck_split box_110000000000010 false check_1100000000000100 check_1100000000000101

private def box_110000000000011 : RayRectangle := box_11000000000001.half false true

private def box_1100000000000110 : RayRectangle := box_110000000000011.half true false

private def box_11000000000001100 : RayRectangle := box_1100000000000110.half false false

private def pw606 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (33384575/33554432:ℚ) (9919885963548,9919885963551) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (956289/33554432:ℚ) (35561345381,35561345385) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (432001/33554432:ℚ) (10092543674,10092543678) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (32335999/33554432:ℚ) (9430609939700,9430609939706) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw182,pw606,![pw607,pw608,pw609,pw610]⟩

private def pw611 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (16649735/16777216:ℚ) (9879835195470,9879835195474) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (389625/16777216:ℚ) (25707239503,25707239507) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (324089/16777216:ℚ) (19199333017,19199333021) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (16190983/16777216:ℚ) (9451866801425,9451866801432) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw611,pw169,![pw612,pw613,pw614,pw615]⟩

private def pw616 := cornerPower qLo qHi (16731053/16777216:ℚ) (9956424403708,9956424403712) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (439379/16777216:ℚ) (31101301874,31101301879) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (242771/16777216:ℚ) (12145765311,12145765315) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (16141229/16777216:ℚ) (9405872853105,9405872853112) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw611,pw606,![pw616,pw617,pw618,pw619]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw208.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw208 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap70Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw183.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001100 : Fin 3 → ℚ := ![(-82229/32768:ℚ), (-184027/131072:ℚ), (-1938375/2097152:ℚ)]

private def mixed_11000000000001100 : ℚ := (50821/512:ℚ)

private def form_11000000000001100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001100 mixed_11000000000001100

private theorem check_11000000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001100) (cross:=mixed_11000000000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001100) (ps:=profiles) box_11000000000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt144 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_11000000000001101 : RayRectangle := box_1100000000000110.half false true

private def box_110000000000011010 : RayRectangle := box_11000000000001101.half true false

private def pw620 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (1044015/1048576:ℚ) (9931146510961,9931146510964) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (25041/1048576:ℚ) (26870320925,26870320929) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (16849/1048576:ℚ) (14339579253,14339579256) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (1011247/1048576:ℚ) (9441662302274,9441662302280) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw611,pw620,![pw621,pw622,pw623,pw624]⟩

private def pw625 := cornerPower qLo qHi (16740421/16777216:ℚ) (9965261653081,9965261653084) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (364475/16777216:ℚ) (23127287723,23127287727) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (298939/16777216:ℚ) (16892072684,16892072688) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (16150597/16777216:ℚ) (9414526558128,9414526558135) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw169,pw620,![pw625,pw626,pw627,pw628]⟩

private def pw629 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap71Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw629.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw629 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap72Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw183.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000011010 : Fin 3 → ℚ := ![(-257871/65536:ℚ), (-194101/65536:ℚ), (-15115993/16777216:ℚ)]

private def mixed_110000000000011010 : ℚ := (50209/256:ℚ)

private def form_110000000000011010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000011010 mixed_110000000000011010

private theorem check_110000000000011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011010) (cross:=mixed_110000000000011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011010) (ps:=profiles) box_110000000000011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt147 pt140 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_110000000000011011 : RayRectangle := box_11000000000001101.half true true

private def pw630 := cornerPower qLo qHi (16768523/16777216:ℚ) (9991788869594,9991788869597) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (401909/16777216:ℚ) (27003632592,27003632596) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (270837/16777216:ℚ) (14445358864,14445358868) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (16113163/16777216:ℚ) (9379964426286,9379964426293) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw169,pw606,![pw630,pw631,pw632,pw633]⟩

private def pw634 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap73Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (3/128:ℚ) pw634.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw634 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000011011 : Fin 3 → ℚ := ![(379/4096:ℚ), (4911/16384:ℚ), (-8092359/8388608:ℚ)]

private def mixed_110000000000011011 : ℚ := (-1289/128:ℚ)

private def form_110000000000011011 : CornerBilinear := cornerBilinearOf 2 shift_110000000000011011 mixed_110000000000011011

private theorem check_110000000000011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011011) (cross:=mixed_110000000000011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011011) (ps:=profiles) box_110000000000011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt146 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap71Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private theorem check_11000000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101 :=
  adaptiveCornerCheck_split box_11000000000001101 true check_110000000000011010 check_110000000000011011

private theorem check_1100000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110 :=
  adaptiveCornerCheck_split box_1100000000000110 false check_11000000000001100 check_11000000000001101

private def box_1100000000000111 : RayRectangle := box_110000000000011.half true true

private def box_11000000000001110 : RayRectangle := box_1100000000000111.half false false

private def box_110000000000011100 : RayRectangle := box_11000000000001110.half true false

private def pw635 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (33433113/33554432:ℚ) (9942754917481,9942754917484) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (1038823/33554432:ℚ) (40547247979,40547247983) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (383463/33554432:ℚ) (8355278671,8355278674) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (32253465/33554432:ℚ) (9392487477970,9392487477977) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw182,pw635,![pw636,pw637,pw638,pw639]⟩

private def pw640 := cornerPower qLo qHi (2094575/2097152:ℚ) (9980530833487,9980530833490) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (59921/2097152:ℚ) (35705678760,35705678764) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (27153/2097152:ℚ) (10183302149,10183302153) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (2012655/2097152:ℚ) (9368965990706,9368965990713) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw611,pw635,![pw640,pw641,pw642,pw643]⟩

private def pw644 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap74Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw644.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw644 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000011100 : Fin 3 → ℚ := ![(3341/65536:ℚ), (11055/32768:ℚ), (-16191741/16777216:ℚ)]

private def mixed_110000000000011100 : ℚ := (-639/64:ℚ)

private def form_110000000000011100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000011100 mixed_110000000000011100

private theorem check_110000000000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011100) (cross:=mixed_110000000000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011100) (ps:=profiles) box_110000000000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt150 pt146 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap69Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_110000000000011101 : RayRectangle := box_11000000000001110.half true true

private theorem check_110000000000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000011101) (main:=2) ![⟨(6512533247,6512533250),
    (585276634656,585276634690),
    (741938606226,741938606264)⟩,⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9746361034200,9746361034208),
    (9792823357690,9792823357696)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001110 :=
  adaptiveCornerCheck_split box_11000000000001110 true check_110000000000011100 check_110000000000011101

private def box_11000000000001111 : RayRectangle := box_1100000000000111.half false true

private theorem check_11000000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000001111) (main:=2) ![⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9357761214071,9357761214079),
    (9723070854223,9723070854231),
    (9792823357690,9792823357696)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000111 :=
  adaptiveCornerCheck_split box_1100000000000111 false check_11000000000001110 check_11000000000001111

private theorem check_110000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011 :=
  adaptiveCornerCheck_split box_110000000000011 true check_1100000000000110 check_1100000000000111

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_split box_11000000000001 false check_110000000000010 check_110000000000011

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def box_110000000000100 : RayRectangle := box_11000000000010.half true false

private def box_1100000000001000 : RayRectangle := box_110000000000100.half true false

private def pw645 := cornerPower qLo qHi (33107485/33554432:ℚ) (9789706076685,9789706076689) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (578019/33554432:ℚ) (16011455566,16011455570) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (971235/33554432:ℚ) (36446276530,36446276535) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (32452125/33554432:ℚ) (9484344990182,9484344990188) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw169,pw207,![pw645,pw646,pw647,pw648]⟩

private def pw649 := cornerPower qLo qHi (16723127/16777216:ℚ) (9948949716862,9948949716866) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (119625/16777216:ℚ) (3955917846,3955917849) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (578377/16777216:ℚ) (48081528529,48081528534) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (16133303/16777216:ℚ) (9398553491862,9398553491869) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw155,pw207,![pw649,pw650,pw651,pw652]⟩

private def shift_1100000000001000 : Fin 3 → ℚ := ![(-31089/131072:ℚ), (11675/65536:ℚ), (-15937639/16777216:ℚ)]

private def mixed_1100000000001000 : ℚ := (-14447/1024:ℚ)

private def form_1100000000001000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001000 mixed_1100000000001000

private theorem check_1100000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001000) (cross:=mixed_1100000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001000) (ps:=profiles) box_1100000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt152 pt74 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw156,pw81] (by decide +kernel) (gx:=gap25Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_1100000000001001 : RayRectangle := box_110000000000100.half true true

private def box_11000000000010010 : RayRectangle := box_1100000000001001.half false false

private def pw653 := cornerPower qLo qHi (33269283/33554432:ℚ) (9865643439158,9865643439161) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (416221/33554432:ℚ) (9514510129,9514510133) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (1071581/33554432:ℚ) (42592402970,42592402975) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (32351779/33554432:ℚ) (9437905211360,9437905211367) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw606,pw207,![pw653,pw654,pw655,pw656]⟩

private def pw657 := cornerPower qLo qHi (33404695/33554432:ℚ) (9929363257170,9929363257173) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (411881/33554432:ℚ) (9357747431,9357747434) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (936169/33554432:ℚ) (34382797241,34382797245) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (32356119/33554432:ℚ) (9439912007258,9439912007265) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw606,pw182,![pw657,pw658,pw659,pw660]⟩

private def shift_11000000000010010 : Fin 3 → ℚ := ![(38775/131072:ℚ), (138627/65536:ℚ), (-4019941/4194304:ℚ)]

private def mixed_11000000000010010 : ℚ := (-69501/512:ℚ)

private def form_11000000000010010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010010 mixed_11000000000010010

private theorem check_11000000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010010) (cross:=mixed_11000000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010010) (ps:=profiles) box_11000000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt139 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw156,pw89] (by decide +kernel) (gx:=gap70Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_11000000000010011 : RayRectangle := box_1100000000001001.half false true

private def pw661 := cornerPower qLo qHi (16762727/16777216:ℚ) (9986315536279,9986315536283) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (145561/16777216:ℚ) (5399115890,5399115893) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (538777/16777216:ℚ) (42969302461,42969302466) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (16107367/16777216:ℚ) (9374617280024,9374617280031) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw155,pw182,![pw661,pw662,pw663,pw664]⟩

private def gap75Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw644.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw644 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010011 : Fin 3 → ℚ := ![(-102111/131072:ℚ), (-14907/4096:ℚ), (-7828553/8388608:ℚ)]

private def mixed_11000000000010011 : ℚ := (14053/128:ℚ)

private def form_11000000000010011 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010011 mixed_11000000000010011

private theorem check_11000000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010011) (cross:=mixed_11000000000010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010011) (ps:=profiles) box_11000000000010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt155 pt153 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw156,pw89] (by decide +kernel) (gx:=gap75Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private theorem check_1100000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001 :=
  adaptiveCornerCheck_split box_1100000000001001 false check_11000000000010010 check_11000000000010011

private theorem check_110000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100 :=
  adaptiveCornerCheck_split box_110000000000100 true check_1100000000001000 check_1100000000001001

private def box_110000000000101 : RayRectangle := box_11000000000010.half true true

private def box_1100000000001010 : RayRectangle := box_110000000000101.half false false

private def box_11000000000010100 : RayRectangle := box_1100000000001010.half true false

private def pw665 := cornerPower qLo qHi (16644713/16777216:ℚ) (9875112393260,9875112393264) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (329111/16777216:ℚ) (19673004503,19673004507) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (394647/16777216:ℚ) (26234391182,26234391186) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (16185961/16777216:ℚ) (9447220571760,9447220571767) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw169,pw611,![pw665,pw666,pw667,pw668]⟩

private def pw669 := cornerPower qLo qHi (33486617/33554432:ℚ) (9967986143115,9967986143118) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (461031/33554432:ℚ) (11188413278,11188413281) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (854247/33554432:ℚ) (29737605077,29737605081) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (32306969/33554432:ℚ) (9417194483011,9417194483018) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw606,pw611,![pw669,pw670,pw671,pw672]⟩

private def shift_11000000000010100 : Fin 3 → ℚ := ![(-168443/131072:ℚ), (-59355/32768:ℚ), (-7782545/8388608:ℚ)]

private def mixed_11000000000010100 : ℚ := (8527/128:ℚ)

private def form_11000000000010100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010100 mixed_11000000000010100

private theorem check_11000000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010100) (cross:=mixed_11000000000010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010100) (ps:=profiles) box_11000000000010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt157 pt155 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap70Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_11000000000010101 : RayRectangle := box_1100000000001010.half true true

private def box_110000000000101010 : RayRectangle := box_11000000000010101.half false false

private def pw673 := cornerPower qLo qHi (33415603/33554432:ℚ) (9934502740758,9934502740762) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (532045/33554432:ℚ) (14040483821,14040483825) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (794189/33554432:ℚ) (26492730349,26492730353) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (32367027/33554432:ℚ) (9444956511147,9444956511154) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw620,pw611,![pw673,pw674,pw675,pw676]⟩

private def pw677 := cornerPower qLo qHi (8372285/8388608:ℚ) (9969176513087,9969176513090) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (147395/8388608:ℚ) (16521995063,16521995067) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (180163/8388608:ℚ) (22711407074,22711407078) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (8077373/8388608:ℚ) (9418360141917,9418360141924) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw620,pw169,![pw677,pw678,pw679,pw680]⟩

private def shift_110000000000101010 : Fin 3 → ℚ := ![(-237875/65536:ℚ), (-303391/65536:ℚ), (-14900721/16777216:ℚ)]

private def mixed_110000000000101010 : ℚ := (29539/128:ℚ)

private def form_110000000000101010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101010 mixed_110000000000101010

private theorem check_110000000000101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101010) (cross:=mixed_110000000000101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101010) (ps:=profiles) box_110000000000101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt157 pt140 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap72Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_110000000000101011 : RayRectangle := box_11000000000010101.half false true

private def box_1100000000001010110 : RayRectangle := box_110000000000101011.half true false

private def pw681 := cornerPower qLo qHi (7/512:ℚ) (11100880060,11100880063) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (8364351/8388608:ℚ) (9954207055513,9954207055516) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (138945/8388608:ℚ) (15046113086,15046113089) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (188097/8388608:ℚ) (24316922922,24316922926) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (8085823/8388608:ℚ) (9433981316946,9433981316952) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw620,pw681,![pw682,pw683,pw684,pw685]⟩

private def pw686 := cornerPower qLo qHi (33520437/33554432:ℚ) (9983947029132,9983947029135) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (492747/33554432:ℚ) (12432663663,12432663666) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (820427/33554432:ℚ) (27893317589,27893317593) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (32275253/33554432:ℚ) (9402545819909,9402545819916) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw606,pw681,![pw686,pw687,pw688,pw689]⟩

private def pw690 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap76Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (7/512:ℚ) pw629.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw629 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001010110 : Fin 3 → ℚ := ![(-13341/16384:ℚ), (-24469/16384:ℚ), (-15793081/16777216:ℚ)]

private def mixed_1100000000001010110 : ℚ := (7981/128:ℚ)

private def form_1100000000001010110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001010110 mixed_1100000000001010110

private theorem check_1100000000001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001010110) (cross:=mixed_1100000000001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001010110) (ps:=profiles) box_1100000000001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt161 pt158 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap73Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private def box_1100000000001010111 : RayRectangle := box_110000000000101011.half true true

private def box_11000000000010101110 : RayRectangle := box_1100000000001010111.half false false

private def pw691 := cornerPower qLo qHi (11/512:ℚ) (22723596135,22723596139) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (2093079/2097152:ℚ) (9969235018552,9969235018555) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (32745/2097152:ℚ) (13702163735,13702163739) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (49129/2097152:ℚ) (26064436441,26064436445) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (2019351/2097152:ℚ) (9418417432907,9418417432914) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw691,pw681,![pw692,pw693,pw694,pw695]⟩

private def pw696 := cornerPower qLo qHi (33521683/33554432:ℚ) (9984535241771,9984535241774) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (557037/33554432:ℚ) (15100084373,15100084377) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (753645/33554432:ℚ) (24381344764,24381344768) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (32276499/33554432:ℚ) (9403121150863,9403121150870) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw691,pw169,![pw696,pw697,pw698,pw699]⟩

private def gap77Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (11/512:ℚ) pw634.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((11/512:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw634 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw700 := cornerPower (2-qHi) (2-qLo) (512/7:ℚ) (59388349037068,59388349039789) (by decide +kernel)

private def gap78Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (1/64:ℚ) pw700.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw700 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010101110 : Fin 3 → ℚ := ![(5689/32768:ℚ), (3931/16384:ℚ), (-8093623/8388608:ℚ)]

private def mixed_11000000000010101110 : ℚ := (-683/64:ℚ)

private def form_11000000000010101110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010101110 mixed_11000000000010101110

private theorem check_11000000000010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010101110) (cross:=mixed_11000000000010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010101110) (ps:=profiles) box_11000000000010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt160 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private def box_11000000000010101111 : RayRectangle := box_1100000000001010111.half false true

private def box_110000000000101011110 : RayRectangle := box_11000000000010101111.half true false

private def pw701 := cornerPower qLo qHi (15/1024:ℚ) (12383630803,12383630807) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (4188195/4194304:ℚ) (9976924871591,9976924871595) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (67549/4194304:ℚ) (14391209105,14391209109) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (96221/4194304:ℚ) (25213217189,25213217193) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (4036643/4194304:ℚ) (9410808098059,9410808098065) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw691,pw701,![pw702,pw703,pw704,pw705]⟩

private def pw706 := cornerPower qLo qHi (4192135/4194304:ℚ) (9991804924822,9991804924825) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (63609/4194304:ℚ) (13083658441,13083658445) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (100473/4194304:ℚ) (27001822265,27001822269) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (4032391/4194304:ℚ) (9395101396825,9395101396832) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw606,pw701,![pw706,pw707,pw708,pw709]⟩

private def pw710 := cornerPower (2-qHi) (2-qLo) (512/11:ℚ) (49230201534901,49230201536920) (by decide +kernel)

private def gap79Cap : ℚ := cornerBlendUpper qHi (11/512:ℚ) (3/128:ℚ) pw710.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((11/512:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw710 (B:=(11/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw711 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap80Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (15/1024:ℚ) pw700.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((15/1024:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw700 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000101011110 : Fin 3 → ℚ := ![(6453/32768:ℚ), (3905/16384:ℚ), (-16194439/16777216:ℚ)]

private def mixed_110000000000101011110 : ℚ := (-347/32:ℚ)

private def form_110000000000101011110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101011110 mixed_110000000000101011110

private theorem check_110000000000101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101011110) (cross:=mixed_110000000000101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101011110) (ps:=profiles) box_110000000000101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt165 pt162 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap79Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_110000000000101011111 : RayRectangle := box_11000000000010101111.half true true

private theorem check_110000000000101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101011111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000101011111) (main:=2) ![⟨(24382319006,24382319010),
    (1057680111100,1057680111146),
    (1112907909340,1112907909388)⟩,⟨(13044233302,13044233306),
    (845389196257,845389196298),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9410678770074,9410678770081),
    (9769611793167,9769611793174),
    (9787024128731,9787024128738)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101111 :=
  adaptiveCornerCheck_split box_11000000000010101111 true check_110000000000101011110 check_110000000000101011111

private theorem check_1100000000001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010111 :=
  adaptiveCornerCheck_split box_1100000000001010111 false check_11000000000010101110 check_11000000000010101111

private theorem check_110000000000101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101011 :=
  adaptiveCornerCheck_split box_110000000000101011 true check_1100000000001010110 check_1100000000001010111

private theorem check_11000000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101 :=
  adaptiveCornerCheck_split box_11000000000010101 false check_110000000000101010 check_110000000000101011

private theorem check_1100000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010 :=
  adaptiveCornerCheck_split box_1100000000001010 true check_11000000000010100 check_11000000000010101

private def box_1100000000001011 : RayRectangle := box_110000000000101.half false true

private def box_11000000000010110 : RayRectangle := box_1100000000001011.half true false

private def box_110000000000101100 : RayRectangle := box_11000000000010110.half false false

private def pw712 := cornerPower qLo qHi (8368161/8388608:ℚ) (9961394528745,9961394528748) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (85983/8388608:ℚ) (7031857572,7031857576) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (249823/8388608:ℚ) (38129061753,38129061758) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (8073249/8388608:ℚ) (9410739738899,9410739738906) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw635,pw182,![pw712,pw713,pw714,pw715]⟩

private def pw716 := cornerPower qLo qHi (33545429/33554432:ℚ) (9995747715964,9995747715967) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (402219/33554432:ℚ) (9012217429,9012217432) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (926507/33554432:ℚ) (33822061640,33822061644) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (32234709/33554432:ℚ) (9383832029325,9383832029332) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw635,pw611,![pw716,pw717,pw718,pw719]⟩

private def shift_110000000000101100 : Fin 3 → ℚ := ![(-20687/65536:ℚ), (-8901/8192:ℚ), (-15946297/16777216:ℚ)]

private def mixed_110000000000101100 : ℚ := (9137/256:ℚ)

private def form_110000000000101100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000101100 mixed_110000000000101100

private theorem check_110000000000101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101100) (cross:=mixed_110000000000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101100) (ps:=profiles) box_110000000000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt158 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap74Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_110000000000101101 : RayRectangle := box_11000000000010110.half false true

private def box_1100000000001011010 : RayRectangle := box_110000000000101101.half true false

private def box_11000000000010110100 : RayRectangle := box_1100000000001011010.half false false

private def pw720 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (33509421/33554432:ℚ) (9978747143797,9978747143800) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (372691/33554432:ℚ) (7986338709,7986338713) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (962515/33554432:ℚ) (35929002175,35929002180) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (32264237/33554432:ℚ) (9397459831536,9397459831543) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw635,pw720,![pw721,pw722,pw723,pw724]⟩

private def pw725 := cornerPower qLo qHi (15/512:ℚ) (37150892412,37150892417) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (33499437/33554432:ℚ) (9974035257425,9974035257428) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (317139/33554432:ℚ) (6183623488,6183623491) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (1038035/33554432:ℚ) (40498509871,40498509876) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (32254253/33554432:ℚ) (9392851185724,9392851185731) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw725,pw182,![pw726,pw727,pw728,pw729]⟩

private def pw730 := cornerPower qLo qHi (16768493/16777216:ℚ) (9991760536862,9991760536865) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (172563/16777216:ℚ) (7070588807,7070588810) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (500243/16777216:ℚ) (38201295268,38201295272) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (16113133/16777216:ℚ) (9379936746648,9379936746655) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw725,pw720,![pw730,pw731,pw732,pw733]⟩

private def pw734 := cornerPower (2-qHi) (2-qLo) (256/7:ℚ) (44541261777816,44541261779528) (by decide +kernel)

private def gap81Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (15/512:ℚ) pw734.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((15/512:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw734 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap82Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw208.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw208 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010110100 : Fin 3 → ℚ := ![(9063/32768:ℚ), (6799/32768:ℚ), (-8108225/8388608:ℚ)]

private def mixed_11000000000010110100 : ℚ := (-193/16:ℚ)

private def form_11000000000010110100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010110100 mixed_11000000000010110100

private theorem check_11000000000010110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010110100) (cross:=mixed_11000000000010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010110100) (ps:=profiles) box_11000000000010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt169 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap81Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private def box_11000000000010110101 : RayRectangle := box_1100000000001011010.half false true

private theorem check_11000000000010110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010110101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000010110101) (main:=2) ![⟨(39132699910,39132699915),
    (1268083794387,1268083794438),
    (1316872427980,1316872428031)⟩,⟨(5510944619,5510944623),
    (585276634656,585276634690),
    (666883404649,666883404685)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9757991327097,9757991327104),
    (9781222460660,9781222460667)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011010 :=
  adaptiveCornerCheck_split box_1100000000001011010 false check_11000000000010110100 check_11000000000010110101

private def box_1100000000001011011 : RayRectangle := box_110000000000101101.half true true

private theorem check_1100000000001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001011011) (main:=2) ![⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(7574532044,7574532048),
    (666883404649,666883404685),
    (741938606226,741938606264)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9372869276701,9372869276708),
    (9746361034200,9746361034208),
    (9781222460660,9781222460667)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101101 :=
  adaptiveCornerCheck_split box_110000000000101101 true check_1100000000001011010 check_1100000000001011011

private theorem check_11000000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010110 :=
  adaptiveCornerCheck_split box_11000000000010110 false check_110000000000101100 check_110000000000101101

private def box_11000000000010111 : RayRectangle := box_1100000000001011.half true true

private def box_110000000000101110 : RayRectangle := box_11000000000010111.half false false

private def box_1100000000001011100 : RayRectangle := box_110000000000101110.half true false

private def box_11000000000010111000 : RayRectangle := box_1100000000001011100.half false false

private def pw735 := cornerPower qLo qHi (13/512:ℚ) (29611959643,29611959648) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (33516381/33554432:ℚ) (9982032358113,9982032358116) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (431267/33554432:ℚ) (10065378343,10065378346) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (890019/33554432:ℚ) (31735357092,31735357096) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (32271197/33554432:ℚ) (9400673082967,9400673082974) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw735,pw611,![pw736,pw737,pw738,pw739]⟩

private def pw740 := cornerPower qLo qHi (16775457/16777216:ℚ) (9998338303836,9998338303839) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (231135/16777216:ℚ) (11236107940,11236107943) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (427743/16777216:ℚ) (29805995767,29805995771) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (16120097/16777216:ℚ) (9386362921877,9386362921884) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw735,pw681,![pw740,pw741,pw742,pw743]⟩

private def gap83Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (13/512:ℚ) pw644.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((13/512:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw644 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010111000 : Fin 3 → ℚ := ![(3641/16384:ℚ), (469/2048:ℚ), (-16200649/16777216:ℚ)]

private def mixed_11000000000010111000 : ℚ := (-713/64:ℚ)

private def form_11000000000010111000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010111000 mixed_11000000000010111000

private theorem check_11000000000010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010111000) (cross:=mixed_11000000000010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010111000) (ps:=profiles) box_11000000000010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt162 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap83Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private def box_11000000000010111001 : RayRectangle := box_1100000000001011100.half false true

private theorem check_11000000000010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010111001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000010111001) (main:=2) ![⟨(31437307556,31437307560),
    (1166255641400,1166255641449),
    (1217925126736,1217925126785)⟩,⟨(9870653213,9870653217),
    (741938606226,741938606264),
    (811950084490,811950084530)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9757991327097,9757991327104),
    (9781222460660,9781222460667)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011100 :=
  adaptiveCornerCheck_split box_1100000000001011100 false check_11000000000010111000 check_11000000000010111001

private def box_1100000000001011101 : RayRectangle := box_110000000000101110.half true true

private theorem check_1100000000001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001011101) (main:=2) ![⟨(29611959643,29611959648),
    (1112907909340,1112907909388),
    (1217925126736,1217925126785)⟩,⟨(12383630803,12383630807),
    (811950084490,811950084530),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9372869276701,9372869276708),
    (9746361034200,9746361034208),
    (9781222460660,9781222460667)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101110 :=
  adaptiveCornerCheck_split box_110000000000101110 true check_1100000000001011100 check_1100000000001011101

private def box_110000000000101111 : RayRectangle := box_11000000000010111.half false true

private theorem check_110000000000101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000101111) (main:=2) ![⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9327572083512,9327572083519),
    (9723070854223,9723070854231),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010111 :=
  adaptiveCornerCheck_split box_11000000000010111 false check_110000000000101110 check_110000000000101111

private theorem check_1100000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011 :=
  adaptiveCornerCheck_split box_1100000000001011 true check_11000000000010110 check_11000000000010111

private theorem check_110000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101 :=
  adaptiveCornerCheck_split box_110000000000101 false check_1100000000001010 check_1100000000001011

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_split box_11000000000010 true check_110000000000100 check_110000000000101

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def box_110000000000110 : RayRectangle := box_11000000000011.half false false

private def box_1100000000001100 : RayRectangle := box_110000000000110.half true false

private def box_11000000000011000 : RayRectangle := box_1100000000001100.half false false

private def box_110000000000110000 : RayRectangle := box_11000000000011000.half true false

private def box_1100000000001100000 : RayRectangle := box_110000000000110000.half false false

private def pw744 := cornerPower qLo qHi (9/512:ℚ) (16532833861,16532833865) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (8363981/8388608:ℚ) (9953509161428,9953509161431) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (155699/8388608:ℚ) (18021438923,18021438927) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (172083/8388608:ℚ) (21118325790,21118325794) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (8085453/8388608:ℚ) (9433297112826,9433297112833) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw744,pw169,![pw745,pw746,pw747,pw748]⟩

private def pw749 := cornerPower qLo qHi (33516043/33554432:ℚ) (9981872808313,9981872808316) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (693749/33554432:ℚ) (21382345749,21382345753) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (628213/33554432:ℚ) (18270510162,18270510166) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (32270859/33554432:ℚ) (9400517027770,9400517027777) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw744,pw620,![pw749,pw750,pw751,pw752]⟩

private def gap84Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (9/512:ℚ) pw183.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw183 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001100000 : Fin 3 → ℚ := ![(4157/32768:ℚ), (17279/65536:ℚ), (-16180733/16777216:ℚ)]

private def mixed_1100000000001100000 : ℚ := (-659/64:ℚ)

private def form_1100000000001100000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001100000 mixed_1100000000001100000

private theorem check_1100000000001100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001100000) (cross:=mixed_1100000000001100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001100000) (ps:=profiles) box_1100000000001100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt148 pt174 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap84Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_1100000000001100001 : RayRectangle := box_110000000000110000.half false true

private def box_11000000000011000010 : RayRectangle := box_1100000000001100001.half true false

private def pw753 := cornerPower qLo qHi (16743157/16777216:ℚ) (9967843189013,9967843189016) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (328971/16777216:ℚ) (19659742129,19659742133) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (16153333/16777216:ℚ) (9417054496640,9417054496647) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw744,pw744,![pw753,pw754,pw754,pw755]⟩

private def pw756 := cornerPower qLo qHi (16760099/16777216:ℚ) (9983834203290,9983834203293) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (312029/16777216:ℚ) (18079352347,18079352350) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (344797/16777216:ℚ) (21179726393,21179726397) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (16137507/16777216:ℚ) (9402435464975,9402435464982) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw620,pw744,![pw756,pw757,pw758,pw759]⟩

private def pw760 := cornerPower (2-qHi) (2-qLo) (512/9:ℚ) (53505965434068,53505965436376) (by decide +kernel)

private def gap85Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (5/256:ℚ) pw760.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw760 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011000010 : Fin 3 → ℚ := ![(153/1024:ℚ), (4195/16384:ℚ), (-4046185/4194304:ℚ)]

private def mixed_11000000000011000010 : ℚ := (-167/16:ℚ)

private def form_11000000000011000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011000010 mixed_11000000000011000010

private theorem check_11000000000011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011000010) (cross:=mixed_11000000000011000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011000010) (ps:=profiles) box_11000000000011000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt174 pt176 pt160 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap85Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel) hx hy)

private def box_11000000000011000011 : RayRectangle := box_1100000000001100001.half true true

private theorem check_11000000000011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011000011) (main:=2) ![⟨(18012083763,18012083767),
    (940534548644,940534548688),
    (1000325106974,1000325107019)⟩,⟨(18012083763,18012083767),
    (940534548644,940534548688),
    (1000325106974,1000325107019)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9418247408409,9418247408416),
    (9769611793167,9769611793174),
    (9792823357690,9792823357696)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100001 :=
  adaptiveCornerCheck_split box_1100000000001100001 true check_11000000000011000010 check_11000000000011000011

private theorem check_110000000000110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110000 :=
  adaptiveCornerCheck_split box_110000000000110000 false check_1100000000001100000 check_1100000000001100001

private def box_110000000000110001 : RayRectangle := box_11000000000011000.half true true

private theorem check_110000000000110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000110001) (main:=2) ![⟨(16532833861,16532833865),
    (877914951986,877914952028),
    (1000325106974,1000325107019)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9746361034200,9746361034208),
    (9792823357690,9792823357696)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011000 :=
  adaptiveCornerCheck_split box_11000000000011000 true check_110000000000110000 check_110000000000110001

private def box_11000000000011001 : RayRectangle := box_1100000000001100.half false true

private def box_110000000000110010 : RayRectangle := box_11000000000011001.half true false

private def box_1100000000001100100 : RayRectangle := box_110000000000110010.half false false

private def box_11000000000011001000 : RayRectangle := box_1100000000001100100.half true false

private def box_110000000000110010000 : RayRectangle := box_11000000000011001000.half false false

private def pw761 := cornerPower qLo qHi (21/1024:ℚ) (21108406672,21108406676) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (4188187/4194304:ℚ) (9976894666612,9976894666615) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (71653/4194304:ℚ) (15801445516,15801445520) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (92133/4194304:ℚ) (23536633583,23536633587) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (4036635/4194304:ℚ) (9410778537319,9410778537325) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw761,pw169,![pw762,pw763,pw764,pw765]⟩

private def pw766 := cornerPower qLo qHi (16768445/16777216:ℚ) (9991715204552,9991715204555) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (303683/16777216:ℚ) (17318918254,17318918257) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (352835/16777216:ℚ) (21967616407,21967616411) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (16129469/16777216:ℚ) (9395013692564,9395013692571) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw761,pw744,![pw766,pw767,pw768,pw769]⟩

private def gap86Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (21/1024:ℚ) pw634.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((21/1024:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw634 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000110010000 : Fin 3 → ℚ := ![(679/4096:ℚ), (4215/16384:ℚ), (-4047525/4194304:ℚ)]

private def mixed_110000000000110010000 : ℚ := (-21/2:ℚ)

private def form_110000000000110010000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110010000 mixed_110000000000110010000

private theorem check_110000000000110010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110010000) (cross:=mixed_110000000000110010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110010000) (ps:=profiles) box_110000000000110010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt177 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw170,pw89] (by decide +kernel) (gx:=gap86Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel) hx hy)

private def box_110000000000110010001 : RayRectangle := box_11000000000011001000.half false true

private theorem check_110000000000110010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110010001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000110010001) (main:=2) ![⟨(21910507968,21910507972),
    (1029286115898,1029286115944),
    (1057680111100,1057680111146)⟩,⟨(15100900715,15100900719),
    (877914951986,877914952028),
    (940534548644,940534548688)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9410678770074,9410678770081),
    (9769611793167,9769611793174),
    (9787024128731,9787024128738)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011001000 :=
  adaptiveCornerCheck_split box_11000000000011001000 false check_110000000000110010000 check_110000000000110010001

private def box_11000000000011001001 : RayRectangle := box_1100000000001100100.half true true

private theorem check_11000000000011001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011001001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011001001) (main:=2) ![⟨(21108406672,21108406676),
    (1000325106974,1000325107019),
    (1057680111100,1057680111146)⟩,⟨(18012083763,18012083767),
    (940534548644,940534548688),
    (1000325106974,1000325107019)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9757991327097,9757991327104),
    (9781222460660,9781222460667)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100100 :=
  adaptiveCornerCheck_split box_1100000000001100100 true check_11000000000011001000 check_11000000000011001001

private def box_1100000000001100101 : RayRectangle := box_110000000000110010.half false true

private theorem check_1100000000001100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001100101) (main:=2) ![⟨(24382319006,24382319010),
    (1057680111100,1057680111146),
    (1112907909340,1112907909388)⟩,⟨(16532833861,16532833865),
    (877914951986,877914952028),
    (1000325106974,1000325107019)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9372869276701,9372869276708),
    (9746361034200,9746361034208),
    (9781222460660,9781222460667)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110010 :=
  adaptiveCornerCheck_split box_110000000000110010 false check_1100000000001100100 check_1100000000001100101

private def box_110000000000110011 : RayRectangle := box_11000000000011001.half true true

private theorem check_110000000000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000110011) (main:=2) ![⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9327572083512,9327572083519),
    (9723070854223,9723070854231),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011001 :=
  adaptiveCornerCheck_split box_11000000000011001 true check_110000000000110010 check_110000000000110011

private theorem check_1100000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100 :=
  adaptiveCornerCheck_split box_1100000000001100 false check_11000000000011000 check_11000000000011001

private def box_1100000000001101 : RayRectangle := box_110000000000110.half true true

private theorem check_1100000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001101) (main:=2) ![⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9676371313717,9676371313726),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110 :=
  adaptiveCornerCheck_split box_110000000000110 true check_1100000000001100 check_1100000000001101

private def box_110000000000111 : RayRectangle := box_11000000000011.half false true

private theorem check_110000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000111) (main:=2) ![⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9207176050528,9207176050536),
    (9629511313651,9629511313660),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_split box_11000000000011 false check_110000000000110 check_110000000000111

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def box_11000000000100 : RayRectangle := box_1100000000010.half false false

private def box_110000000001000 : RayRectangle := box_11000000000100.half true false

private def box_1100000000010000 : RayRectangle := box_110000000001000.half false false

private def box_11000000000100000 : RayRectangle := box_1100000000010000.half true false

private def pw770 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (8344927/8388608:ℚ) (9917593921151,9917593921155) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (371361/8388608:ℚ) (71470924822,71470924827) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (43681/8388608:ℚ) (2403814002,2403814005) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (8017247/8388608:ℚ) (9307483791766,9307483791774) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw3,pw770,![pw771,pw772,pw773,pw774]⟩

private def pw775 := cornerPower qLo qHi (4184133/4194304:ℚ) (9961592635825,9961592635829) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (174011/4194304:ℚ) (64483700511,64483700516) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (26555/4194304:ℚ) (3276712880,3276712883) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (4003909/4194304:ℚ) (9290140073442,9290140073450) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw207,pw770,![pw775,pw776,pw777,pw778]⟩

private def gap87Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw170.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000100000 : Fin 3 → ℚ := ![(-445/32768:ℚ), (28623/65536:ℚ), (-8116681/8388608:ℚ)]

private def mixed_11000000000100000 : ℚ := (-2693/256:ℚ)

private def form_11000000000100000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000100000 mixed_11000000000100000

private theorem check_11000000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000100000) (cross:=mixed_11000000000100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000100000) (ps:=profiles) box_11000000000100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt180 pt142 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw156,pw170,pw89] (by decide +kernel) (gx:=gap67Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_11000000000100001 : RayRectangle := box_1100000000010000.half true true

private theorem check_11000000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000100001) (main:=2) ![⟨(508052633,508052636),
    (0,0),
    (390184423104,390184423130)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9297418971281,9297418971289),
    (9699741024425,9699741024433),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010000 :=
  adaptiveCornerCheck_split box_1100000000010000 true check_11000000000100000 check_11000000000100001

private def box_1100000000010001 : RayRectangle := box_110000000001000.half false true

private theorem check_1100000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000010001) (main:=2) ![⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9297418971281,9297418971289),
    (9676371313717,9676371313726),
    (9792823357690,9792823357696)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000 :=
  adaptiveCornerCheck_split box_110000000001000 false check_1100000000010000 check_1100000000010001

private def box_110000000001001 : RayRectangle := box_11000000000100.half true true

private theorem check_110000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000001001) (main:=2) ![⟨(1524157901,1524157904),
    (0,0),
    (585276634656,585276634690)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9087358276476,9087358276484),
    (9582488958570,9582488958580),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100 :=
  adaptiveCornerCheck_split box_11000000000100 true check_110000000001000 check_110000000001001

private def box_11000000000101 : RayRectangle := box_1100000000010.half false true

private theorem check_11000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000101) (main:=2) ![⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9087358276476,9087358276484),
    (9535302314482,9535302314493),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_split box_1100000000010 false check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000011) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9440428223900,9440428223913),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def box_11000000001000 : RayRectangle := box_1100000000100.half true false

private def box_110000000010000 : RayRectangle := box_11000000001000.half false false

private def box_1100000000100000 : RayRectangle := box_110000000010000.half true false

private def box_11000000001000000 : RayRectangle := box_1100000000100000.half false false

private def box_110000000010000000 : RayRectangle := box_11000000001000000.half true false

private def pw779 := cornerPower qLo qHi (33405337/33554432:ℚ) (9929665718842,9929665718845) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (214631/33554432:ℚ) (3330437047,3330437050) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (1197671/33554432:ℚ) (50804910406,50804910411) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (32291225/33554432:ℚ) (9409921752636,9409921752643) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw155,pw600,![pw779,pw780,pw781,pw782]⟩

private def pw783 := cornerPower qLo qHi (16722265/16777216:ℚ) (9948136924792,9948136924796) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (54951/16777216:ℚ) (1152851759,1152851763) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (710311/16777216:ℚ) (66591132050,66591132055) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (16066905/16777216:ℚ) (9337320098225,9337320098232) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw770,pw3,![pw783,pw784,pw785,pw786]⟩

private def pw787 := cornerPower qLo qHi (33490327/33554432:ℚ) (9969736566571,9969736566574) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (129641/33554432:ℚ) (1497868086,1497868089) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (1374825/33554432:ℚ) (63220891272,63220891278) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (32114071/33554432:ℚ) (9328230888515,9328230888523) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw770,pw600,![pw787,pw788,pw789,pw790]⟩

private def gap88Cap : ℚ := 4*(pw690.cert.values.hi)

private theorem gap88 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_uniform pw690 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010000000 : Fin 3 → ℚ := ![(50041/131072:ℚ), (3383/16384:ℚ), (-16262159/16777216:ℚ)]

private def mixed_110000000010000000 : ℚ := (-3959/256:ℚ)

private def form_110000000010000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010000000 mixed_110000000010000000

private theorem check_110000000010000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010000000) (cross:=mixed_110000000010000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010000000) (ps:=profiles) box_110000000010000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt182 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw156,pw89] (by decide +kernel) (gx:=gap87Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private def box_110000000010000001 : RayRectangle := box_11000000001000000.half true true

private def pw791 := cornerPower qLo qHi (33535031/33554432:ℚ) (9990837378227,9990837378230) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (150473/33554432:ℚ) (1896908268,1896908271) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (1330121/33554432:ℚ) (59993812785,59993812790) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (32093239/33554432:ℚ) (9318641929359,9318641929366) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw770,pw207,![pw791,pw792,pw793,pw794]⟩

private def pw795 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap89Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (1/256:ℚ) pw795.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw795 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010000001 : Fin 3 → ℚ := ![(49869/131072:ℚ), (6999/32768:ℚ), (-2032799/2097152:ℚ)]

private def mixed_110000000010000001 : ℚ := (-3787/256:ℚ)

private def form_110000000010000001 : CornerBilinear := cornerBilinearOf 2 shift_110000000010000001 mixed_110000000010000001

private theorem check_110000000010000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010000001) (cross:=mixed_110000000010000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010000001) (ps:=profiles) box_110000000010000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt182 pt153 pt184 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw156,pw89] (by decide +kernel) (gx:=gap87Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private theorem check_11000000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000000 :=
  adaptiveCornerCheck_split box_11000000001000000 true check_110000000010000000 check_110000000010000001

private def box_11000000001000001 : RayRectangle := box_1100000000100000.half false true

private theorem check_11000000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001000001) (main:=2) ![⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(508052633,508052636),
    (0,0),
    (390184423104,390184423130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9297418971281,9297418971289),
    (9699741024425,9699741024433),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100000 :=
  adaptiveCornerCheck_split box_1100000000100000 false check_11000000001000000 check_11000000001000001

private def box_1100000000100001 : RayRectangle := box_110000000010000.half true true

private def box_11000000001000010 : RayRectangle := box_1100000000100001.half false false

private def box_110000000010000100 : RayRectangle := box_11000000001000010.half false false

private def box_1100000000100001000 : RayRectangle := box_110000000010000100.half true false

private def pw796 := cornerPower qLo qHi (3/512:ℚ) (2898197679,2898197682) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (33486283/33554432:ℚ) (9967828563389,9967828563392) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (264757/33554432:ℚ) (4644922684,4644922687) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (1116725/33554432:ℚ) (45471222119,45471222124) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (32241099/33554432:ℚ) (9386780531821,9386780531828) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw155,pw796,![pw797,pw798,pw799,pw800]⟩

private def pw801 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (16746219/16777216:ℚ) (9970732612870,9970732612873) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (96533/16777216:ℚ) (2815879803,2815879806) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (620821/16777216:ℚ) (53792830534,53792830539) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (16090859/16777216:ℚ) (9359393860212,9359393860219) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw801,pw207,![pw802,pw803,pw804,pw805]⟩

private def pw806 := cornerPower qLo qHi (16767111/16777216:ℚ) (9990455374477,9990455374480) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (108409/16777216:ℚ) (3384384026,3384384029) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (599929/16777216:ℚ) (50952029066,50952029071) (by decide +kernel)

private def pw809 := cornerPower qLo qHi (16078983/16777216:ℚ) (9348447646963,9348447646970) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw801,pw796,![pw806,pw807,pw808,pw809]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw170.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap91Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (3/512:ℚ) pw605.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((3/512:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw605 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100001000 : Fin 3 → ℚ := ![(11431/32768:ℚ), (6779/32768:ℚ), (-4061897/4194304:ℚ)]

private def mixed_1100000000100001000 : ℚ := (-1755/128:ℚ)

private def form_1100000000100001000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100001000 mixed_1100000000100001000

private theorem check_1100000000100001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100001000) (cross:=mixed_1100000000100001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100001000) (ps:=profiles) box_1100000000100001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt186 pt187 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw170,pw156,pw89] (by decide +kernel) (gx:=gap90Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private def box_1100000000100001001 : RayRectangle := box_110000000010000100.half true true

private theorem check_1100000000100001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100001001) (main:=2) ![⟨(45302702149,45302702154),
    (1316872427980,1316872428031),
    (1410801822968,1410801823021)⟩,⟨(3700293352,3700293355),
    (494625737483,494625737513),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9372869276701,9372869276708),
    (9746361034200,9746361034208),
    (9781222460660,9781222460667)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000100 :=
  adaptiveCornerCheck_split box_110000000010000100 true check_1100000000100001000 check_1100000000100001001

private def box_110000000010000101 : RayRectangle := box_11000000001000010.half false true

private theorem check_110000000010000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010000101) (main:=2) ![⟨(54036251293,54036251298),
    (1410801822968,1410801823021),
    (1500487660462,1500487660517)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9327572083512,9327572083519),
    (9723070854223,9723070854231),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000010 :=
  adaptiveCornerCheck_split box_11000000001000010 false check_110000000010000100 check_110000000010000101

private def box_11000000001000011 : RayRectangle := box_1100000000100001.half false true

private theorem check_11000000001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001000011) (main:=2) ![⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9676371313717,9676371313726),
    (9746361034200,9746361034208)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001 :=
  adaptiveCornerCheck_split box_1100000000100001 false check_11000000001000010 check_11000000001000011

private theorem check_110000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000 :=
  adaptiveCornerCheck_split box_110000000010000 true check_1100000000100000 check_1100000000100001

private def box_110000000010001 : RayRectangle := box_11000000001000.half false true

private theorem check_110000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010001) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(1524157901,1524157904),
    (0,0),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9087358276476,9087358276484),
    (9582488958570,9582488958580),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_split box_11000000001000 false check_110000000010000 check_110000000010001

private def box_11000000001001 : RayRectangle := box_1100000000100.half true true

private theorem check_11000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9087358276476,9087358276484),
    (9535302314482,9535302314493),
    (9769611793167,9769611793174)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 true check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9440428223900,9440428223913),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000011) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000001) (main:=2) ![⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000001) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted (r:=box_11000001) (main:=2) ![⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted (r:=box_1100001) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted (r:=box_110001) (main:=2) ![⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted (r:=box_11001) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted (r:=box_1101) (main:=2) ![⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(0,0),
    (6666666666663,6666666666715),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def pw810 := cornerPower qLo qHi (9683739/8388608:ℚ) (12555310131151,12555310131173) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (1295131/8388608:ℚ) (517605814733,517605814746) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (2899173/8388608:ℚ) (1856407477851,1856407477875) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (5489435/8388608:ℚ) (5106340071310,5106340071337) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw810,pw811,pw812,pw813]⟩

private def pw814 := cornerPower qLo qHi (3322115/2097152:ℚ) (20732484149058,20732484149163) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (872189/2097152:ℚ) (2489422963305,2489422963332) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (176387/2097152:ℚ) (197654374956,197654374965) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw814,pw815,pw816,pw816]⟩

private def pw817 := cornerPower qLo qHi (5746169/4194304:ℚ) (16470003071613,16470003071671) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (1551865/4194304:ℚ) (2068253347600,2068253347625) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (2642439/4194304:ℚ) (4808055297959,4808055297985) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw817,pw818,pw819,pw818]⟩

private def pw820 := cornerPower qLo qHi (65507159/33554432:ℚ) (28873086969316,28873086969525) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (1601705/33554432:ℚ) (80537709996,80537710002) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw820,pw821,pw821,pw821]⟩

private def gap92Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap92 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw822 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_111 : Fin 3 → ℚ := ![(288553/2097152:ℚ), (7477255/16777216:ℚ), (-920209/1048576:ℚ)]

private def mixed_111 : ℚ := (-5118923/8388608:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 2 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt189 pt190 pt191 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw822,pw449,pw17,pw17] (by decide +kernel) (gx:=gap9Cap) (gy:=gap92Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) hp (by decide +kernel) hx hy)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(971846817/2097152000:ℚ), (3571556151/8388608000:ℚ), (929664581/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(995046561/2097152000:ℚ), (347875717/838860800:ℚ), (464832293/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(995046561/2097152000:ℚ), (1785778073/4194304000:ℚ), (83686561/838860800:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox1001100Ray2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(971846817/2097152000:ℚ), (3571556151/8388608000:ℚ), (929664581/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(995046561/2097152000:ℚ), (347875717/838860800:ℚ), (464832293/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(995046561/2097152000:ℚ), (1785778073/4194304000:ℚ), (83686561/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1001100Ray2.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

