-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:26:14.346126+00:00
-- url     : https://prove2.me/submissions/998d9d7d-390c-4dfb-955e-c4175dd95faf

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

namespace HlawkaExplicitZeroBox010111Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(117/800:ℚ), (499/1200:ℚ), (1051/2400:ℚ), (0:ℚ)],![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ)]⟩,
  ⟨![(11583/80000:ℚ), (16467/40000:ℚ), (34683/80000:ℚ), (1/100:ℚ)],![(332220024851843/768000000000000:ℚ), (158746591685707/384000000000000:ℚ), (118286791776743/768000000000000:ℚ)]⟩,
  ⟨![(31/240:ℚ), (1039/2400:ℚ), (1051/2400:ℚ), (0:ℚ)],![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ)]⟩,
  ⟨![(1023/8000:ℚ), (34287/80000:ℚ), (34683/80000:ℚ), (1/100:ℚ)],![(332951875234291/768000000000000:ℚ), (329642178624199/768000000000000:ℚ), (10540594614151/76800000000000:ℚ)]⟩,
  ⟨![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)],![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)]⟩,
  ⟨![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)],![(21513889239173/48000000000000:ℚ), (39787303736599/96000000000000:ℚ), (2636983557011/19200000000000:ℚ)]⟩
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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (14209277/16777216:ℚ) (7685077645289,7685077645305) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (19345155/16777216:ℚ) (12532381429188,12532381429210) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (14209791/33554432:ℚ) (2561839421348,2561839421374) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (30987007/33554432:ℚ) (8814697889957,8814697889967) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (36121857/33554432:ℚ) (11239598053929,11239598053940) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (20772459/33554432:ℚ) (4676409881676,4676409881703) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (29559189/33554432:ℚ) (8179676381693,8179676381707) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (37549675/33554432:ℚ) (11951857016760,11951857016777) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (6859117/33554432:ℚ) (807602010094,807602010110) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (23636333/33554432:ℚ) (5738740494401,5738740494425) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (26695315/33554432:ℚ) (6959686865684,6959686865704) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(1333355/8388608:ℚ), (1333869/8388608:ℚ), (-5229313/8388608:ℚ)]

private def mixed_0000 : ℚ := (295421/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 1 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw19 := cornerPower qLo qHi (3721277/16777216:ℚ) (919158289964,919158289982) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (16304189/16777216:ℚ) (9556825680745,9556825680751) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (17250243/16777216:ℚ) (10450544802894,10450544802900) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (2678073/8388608:ℚ) (1637075180239,1637075180261) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (6872377/8388608:ℚ) (7290701397177,7290701397195) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (7807687/8388608:ℚ) (8924844796357,8924844796367) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4775225/8388608:ℚ) (4094170452950,4094170452977) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (4098651/33554432:ℚ) (357072621680,357072621691) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (29264475/33554432:ℚ) (8050794075107,8050794075121) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (29455781/33554432:ℚ) (8134368691191,8134368691205) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (12487259/33554432:ℚ) (2087386662248,2087386662273) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw33.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw34 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_000100 : Fin 3 → ℚ := ![(1003997/4194304:ℚ), (4691305/16777216:ℚ), (-1958549/4194304:ℚ)]

private def mixed_000100 : ℚ := (38399/262144:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 1 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw35,pw36,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private def box_0001010000 : RayRectangle := box_000101000.half true false

private theorem check_0001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000 :=
  adaptiveCornerCheck_omitted (r:=box_0001010000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010001 : RayRectangle := box_000101000.half true true

private theorem check_0001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001 :=
  adaptiveCornerCheck_omitted (r:=box_0001010001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 true check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def pw38 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3298337/16777216:ℚ) (759177052970,759177052986) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (15881249/16777216:ℚ) (9166890359315,9166890359324) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (16624607/16777216:ℚ) (9856212606009,9856212606013) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (4346913/16777216:ℚ) (1175865809586,1175865809606) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (3432351/33554432:ℚ) (269548168981,269548168991) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (32792479/33554432:ℚ) (9642485194731,9642485194736) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (32219233/33554432:ℚ) (9376692440660,9376692440667) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (5529503/33554432:ℚ) (573948931227,573948931241) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw38,pw31,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (1439101/8388608:ℚ) (611723110666,611723110681) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (7730557/8388608:ℚ) (8785509151138,8785509151149) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (7998083/8388608:ℚ) (9272246027754,9272246027761) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (2487677/8388608:ℚ) (1456480851642,1456480851664) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw47,pw13,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (165161/2097152:ℚ) (178090755600,178090755607) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (2000169/2097152:ℚ) (9277011014814,9277011014821) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (1931991/2097152:ℚ) (8780838955793,8780838955804) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (427305/2097152:ℚ) (803456173471,803456173487) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw47,pw31,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw58.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_000101001 : Fin 3 → ℚ := ![(19331/65536:ℚ), (1489011/4194304:ℚ), (-154873/1048576:ℚ)]

private def mixed_000101001 : ℚ := (50495/131072:ℚ)

private def form_000101001 : CornerBilinear := cornerBilinearOf 1 shift_000101001 mixed_000101001

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101001) (cross:=mixed_000101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101001) (ps:=profiles) box_000101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw35,pw35,pw60] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def pw61 := cornerPower qLo qHi (1142351/33554432:ℚ) (47136114629,47136114634) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (30502479/33554432:ℚ) (8597242296698,8597242296709) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (28217777/33554432:ℚ) (7599200023506,7599200023523) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (9530959/33554432:ℚ) (1360311697101,1360311697123) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw22,pw31,![pw61,pw62,pw63,pw64]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_00010101 : Fin 3 → ℚ := ![(754455/2097152:ℚ), (6907085/16777216:ℚ), (21505/524288:ℚ)]

private def mixed_00010101 : ℚ := (19691/32768:ℚ)

private def form_00010101 : CornerBilinear := cornerBilinearOf 1 shift_00010101 mixed_00010101

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010101) (cross:=mixed_00010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010101) (ps:=profiles) box_00010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw66,pw66,pw67] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def box_0001011000 : RayRectangle := box_000101100.half false false

private theorem check_0001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011000 :=
  adaptiveCornerCheck_omitted (r:=box_0001011000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011001 : RayRectangle := box_000101100.half false true

private def pw68 := cornerPower qLo qHi (488859/8388608:ℚ) (110497850801,110497850807) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (8353179/8388608:ℚ) (9933142387716,9933142387720) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (7899749/8388608:ℚ) (9092212025730,9092212025739) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (1013147/8388608:ℚ) (350733126461,350733126472) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw38,pw57,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1223947/33554432:ℚ) (52582845681,52582845685) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (32681227/33554432:ℚ) (9590687528302,9590687528308) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (30233333/33554432:ℚ) (8477317964644,8477317964656) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (5418251/33554432:ℚ) (555754287759,555754287773) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw47,pw57,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw76.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011001 : Fin 3 → ℚ := ![(375373/1048576:ℚ), (1789423/4194304:ℚ), (445951/1048576:ℚ)]

private def mixed_0001011001 : ℚ := (29143/32768:ℚ)

private def form_0001011001 : CornerBilinear := cornerBilinearOf 1 shift_0001011001 mixed_0001011001

private theorem check_0001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011001) (cross:=mixed_0001011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011001) (ps:=profiles) box_0001011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw35,pw66,pw59] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_split box_000101100 false check_0001011000 check_0001011001

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half true false

private def box_00010110100 : RayRectangle := box_0001011010.half false false

private theorem check_00010110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110100 :=
  adaptiveCornerCheck_omitted (r:=box_00010110100) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(175838397709,175838397717),
    (2962962962958,2962962963027),
    (1316872427980,1316872428031)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010110101 : RayRectangle := box_0001011010.half false true

private theorem check_00010110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110101 :=
  adaptiveCornerCheck_omitted (r:=box_00010110101) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(446386514298,446386514310),
    (3756064194031,3756064194101),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_split box_0001011010 false check_00010110100 check_00010110101

private def box_0001011011 : RayRectangle := box_000101101.half true true

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(175838397709,175838397717),
    (3376097236044,3376097236114),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 true check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def pw77 := cornerPower qLo qHi (7165/8388608:ℚ) (136957001,136957004) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (7871485/8388608:ℚ) (9040706485437,9040706485446) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (6808579/8388608:ℚ) (7183720538898,7183720538917) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (2104317/8388608:ℚ) (1117133881760,1117133881779) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw22,pw57,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_000101110 : Fin 3 → ℚ := ![(1206803/2097152:ℚ), (10350091/16777216:ℚ), (1764513/1048576:ℚ)]

private def mixed_000101110 : ℚ := (152469/65536:ℚ)

private def form_000101110 : CornerBilinear := cornerBilinearOf 1 shift_000101110 mixed_000101110

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101110) (cross:=mixed_000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101110) (ps:=profiles) box_000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw35,pw16,pw60] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_000101111 : RayRectangle := box_00010111.half true true

private def box_0001011110 : RayRectangle := box_000101111.half true false

private def pw82 := cornerPower qLo qHi (589797/33554432:ℚ) (16531634357,16531634361) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (33095653/33554432:ℚ) (9784161412933,9784161412937) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (29818907/33554432:ℚ) (8293879493902,8293879493915) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (4784101/33554432:ℚ) (456248744917,456248744930) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw47,pw56,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (171237/16777216:ℚ) (6984669214,6984669218) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (16081691/16777216:ℚ) (9350943218179,9350943218186) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (13278437/16777216:ℚ) (6902568120487,6902568120507) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (4023067/16777216:ℚ) (1040076984616,1040076984635) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw22,pw56,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw91.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_0001011110 : Fin 3 → ℚ := ![(1427897/2097152:ℚ), (6024039/8388608:ℚ), (865625/262144:ℚ)]

private def mixed_0001011110 : ℚ := (32877/8192:ℚ)

private def form_0001011110 : CornerBilinear := cornerBilinearOf 1 shift_0001011110 mixed_0001011110

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011110) (cross:=mixed_0001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011110) (ps:=profiles) box_0001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw35,pw92,pw93] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0001011111 : RayRectangle := box_000101111.half true true

private def box_00010111110 : RayRectangle := box_0001011111.half false false

private def box_000101111100 : RayRectangle := box_00010111110.half true false

private def pw94 := cornerPower qLo qHi (77415/8388608:ℚ) (5954093169,5954093172) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (8334951/8388608:ℚ) (9898809089387,9898809089390) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (7393689/8388608:ℚ) (8186505024708,8186505024722) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (1125991/8388608:ℚ) (414636051580,414636051592) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw47,pw90,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (26137/16777216:ℚ) (355037793,355037796) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (16279065/16777216:ℚ) (9533495053383,9533495053389) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (14129639/16777216:ℚ) (7616921886374,7616921886390) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (3171865/16777216:ℚ) (713558991878,713558991893) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw98,pw56,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (34363/16777216:ℚ) (547802657,547802660) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (16480709/16777216:ℚ) (9721337987025,9721337987029) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (13927995/16777216:ℚ) (7445355351199,7445355351217) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (3111365/16777216:ℚ) (692107699230,692107699246) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw98,pw90,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw107.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw109 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw109.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101111100 : Fin 3 → ℚ := ![(829327/1048576:ℚ), (13737253/16777216:ℚ), (2209925/262144:ℚ)]

private def mixed_000101111100 : ℚ := (159137/16384:ℚ)

private def form_000101111100 : CornerBilinear := cornerBilinearOf 1 shift_000101111100 mixed_000101111100

private theorem check_000101111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111100) (cross:=mixed_000101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111100) (ps:=profiles) box_000101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw35,pw92,pw59] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_000101111101 : RayRectangle := box_00010111110.half true true

private def box_0001011111010 : RayRectangle := box_000101111101.half false false

private theorem check_0001011111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111010 :=
  adaptiveCornerCheck_omitted (r:=box_0001011111010) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(486326261651,486326261664),
    (3569670374969,3569670375039),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011111011 : RayRectangle := box_000101111101.half false true

private def pw110 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (65275/33554432:ℚ) (504849449,504849452) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (33095419/33554432:ℚ) (9784051768495,9784051768499) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (28770565/33554432:ℚ) (7836499786347,7836499786363) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (5308155/33554432:ℚ) (537962559290,537962559304) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw110,pw90,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (27287/16777216:ℚ) (380113653,380113656) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (16749929/16777216:ℚ) (9974233929156,9974233929159) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (14183063/16777216:ℚ) (7662618454519,7662618454536) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (2594153/16777216:ℚ) (518838710616,518838710630) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw110,pw115,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (148847/16777216:ℚ) (5593568343,5593568346) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (16628369/16777216:ℚ) (9859747897277,9859747897281) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (13780335/16777216:ℚ) (7320637693102,7320637693120) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (2996881/16777216:ℚ) (652181043281,652181043296) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw98,pw115,![pw120,pw121,pw122,pw123]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw107.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw108.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw108 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011111011 : Fin 3 → ℚ := ![(17573/32768:ℚ), (5079201/8388608:ℚ), (-1401959/131072:ℚ)]

private def mixed_0001011111011 : ℚ := (-109119/8192:ℚ)

private def form_0001011111011 : CornerBilinear := cornerBilinearOf 1 shift_0001011111011 mixed_0001011111011

private theorem check_0001011111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011111011) (cross:=mixed_0001011111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011111011) (ps:=profiles) box_0001011111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt19 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw35,pw15,pw65] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_000101111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111101 :=
  adaptiveCornerCheck_split box_000101111101 false check_0001011111010 check_0001011111011

private theorem check_00010111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111110 :=
  adaptiveCornerCheck_split box_00010111110 true check_000101111100 check_000101111101

private def box_00010111111 : RayRectangle := box_0001011111.half false true

private def pw124 := cornerPower qLo qHi (473031/16777216:ℚ) (34960457182,34960457187) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (16304185/16777216:ℚ) (9556821964594,9556821964599) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (13055943/16777216:ℚ) (6720152335378,6720152335399) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (3721273/16777216:ℚ) (919156724017,919156724034) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw22,pw115,![pw124,pw125,pw126,pw127]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw90.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw90 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_00010111111 : Fin 3 → ℚ := ![(25013/65536:ℚ), (4025369/8388608:ℚ), (-780685/131072:ℚ)]

private def mixed_00010111111 : ℚ := (-63405/8192:ℚ)

private def form_00010111111 : CornerBilinear := cornerBilinearOf 1 shift_00010111111 mixed_00010111111

private theorem check_00010111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111111) (cross:=mixed_00010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111111) (ps:=profiles) box_00010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt22 pt16 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw35,pw128,pw33] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_split box_0001011111 false check_00010111110 check_00010111111

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_split box_000101111 true check_0001011110 check_0001011111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_split box_00010111 true check_000101110 check_000101111

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw129 := cornerPower qLo qHi (727947/33554432:ℚ) (23076871298,23076871302) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (25893771/33554432:ℚ) (6631399581789,6631399581810) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (24437877/33554432:ℚ) (6050234283624,6050234283647) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (17505163/33554432:ℚ) (3565458457019,3565458457046) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw129,pw130,pw131,pw132]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_000110 : Fin 3 → ℚ := ![(1306071/4194304:ℚ), (5597527/16777216:ℚ), (-242981/1048576:ℚ)]

private def mixed_000110 : ℚ := (482471/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw15,pw16,pw134] (by decide +kernel) (gx:=gap14Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def pw135 := cornerPower qLo qHi (4473833/33554432:ℚ) (410248186198,410248186210) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (29080599/33554432:ℚ) (7970765981382,7970765981398) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (21251049/33554432:ℚ) (4848325299465,4848325299492) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (12303383/33554432:ℚ) (2038879986513,2038879986538) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw115,![pw135,pw136,pw137,pw138]⟩

private def gap15Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_000111 : Fin 3 → ℚ := ![(666533/4194304:ℚ), (5247841/16777216:ℚ), (-660805/2097152:ℚ)]

private def mixed_000111 : ℚ := (-157067/1048576:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 1 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw35,pw92,pw140] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_omitted (r:=box_001000000) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(41152263373,41152263377),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000001 : RayRectangle := box_00100000.half true true

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_omitted (r:=box_001000001) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def box_0010000100 : RayRectangle := box_001000010.half true false

private def box_00100001000 : RayRectangle := box_0010000100.half false false

private def box_001000010000 : RayRectangle := box_00100001000.half true false

private def box_0010000100000 : RayRectangle := box_001000010000.half false false

private theorem check_0010000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000100000) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(407724319354,407724319366),
    (3376097236044,3376097236114),
    (2740331535159,2740331535227)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000100001 : RayRectangle := box_001000010000.half false true

private def box_00100001000010 : RayRectangle := box_0010000100001.half true false

private def box_001000010000100 : RayRectangle := box_00100001000010.half false false

private theorem check_001000010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010000100 :=
  adaptiveCornerCheck_omitted (r:=box_001000010000100) (main:=1) ![⟨(7527459094576,7527459094594),
    (9053944576526,9053944576545),
    (8955486226506,8955486226527)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1524157901,1524157904),
    (0,0),
    (585276634656,585276634690)⟩,⟨(548569802363,548569802377),
    (3569670374969,3569670375039),
    (3276303236396,3276303236466)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000010000101 : RayRectangle := box_00100001000010.half false true

private def box_0010000100001010 : RayRectangle := box_001000010000101.half true false

private def pw141 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (164487/33554432:ℚ) (2184447364,2184447367) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (33389945/33554432:ℚ) (9922415113249,9922415113252) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (27951751/33554432:ℚ) (7485963270680,7485963270698) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (5602681/33554432:ℚ) (586034342080,586034342094) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw141,pw115,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (111891/16777216:ℚ) (3558286242,3558286245) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (16730861/16777216:ℚ) (9956243311865,9956243311869) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (13939987/16777216:ℚ) (7455518230780,7455518230798) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (2771693/16777216:ℚ) (576234572972,576234572986) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw141,pw146,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (22775/2097152:ℚ) (7706581764,7706581768) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (2082569/2097152:ℚ) (9890010577062,9890010577066) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (1718519/2097152:ℚ) (7293558369983,7293558370001) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (370441/2097152:ℚ) (640714450206,640714450221) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw98,pw146,![pw151,pw152,pw153,pw154]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-53/64:ℚ) (-13/16:ℚ) pw107.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-53/64:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap17Cap : ℚ := 4*(pw155.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw155 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000100001010 : Fin 3 → ℚ := ![(128937/262144:ℚ), (4776379/8388608:ℚ), (-193271/32768:ℚ)]

private def mixed_0010000100001010 : ℚ := (-7411/1024:ℚ)

private def form_0010000100001010 : CornerBilinear := cornerBilinearOf 1 shift_0010000100001010 mixed_0010000100001010

private theorem check_0010000100001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000100001010) (cross:=mixed_0010000100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000100001010) (ps:=profiles) box_0010000100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt22 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw35,pw128,pw65] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_0010000100001011 : RayRectangle := box_001000010000101.half true true

private def pw156 := cornerPower qLo qHi (8963/1048576:ℚ) (5273091710,5273091713) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1047805/1048576:ℚ) (9988348548306,9988348548309) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (869123/1048576:ℚ) (7426701427524,7426701427542) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (171261/1048576:ℚ) (565883890844,565883890858) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw141,pw108,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (433655/33554432:ℚ) (10153857185,10153857189) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (33382921/33554432:ℚ) (9919107014535,9919107014539) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (27434487/33554432:ℚ) (7267586315609,7267586315628) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (5857801/33554432:ℚ) (628889305959,628889305974) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw98,pw108,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw164.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000100001011 : Fin 3 → ℚ := ![(127747/262144:ℚ), (9493427/16777216:ℚ), (-327211/65536:ℚ)]

private def mixed_0010000100001011 : ℚ := (-6221/1024:ℚ)

private def form_0010000100001011 : CornerBilinear := cornerBilinearOf 1 shift_0010000100001011 mixed_0010000100001011

private theorem check_0010000100001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000100001011) (cross:=mixed_0010000100001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000100001011) (ps:=profiles) box_0010000100001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw35,pw128,pw65] (by decide +kernel) (gx:=gap16Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_001000010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010000101 :=
  adaptiveCornerCheck_split box_001000010000101 true check_0010000100001010 check_0010000100001011

private theorem check_00100001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000010 :=
  adaptiveCornerCheck_split box_00100001000010 false check_001000010000100 check_001000010000101

private def box_00100001000011 : RayRectangle := box_0010000100001.half true true

private def box_001000010000110 : RayRectangle := box_00100001000011.half false false

private theorem check_001000010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010000110 :=
  adaptiveCornerCheck_omitted (r:=box_001000010000110) (main:=1) ![⟨(7527459094576,7527459094594),
    (9053944576526,9053944576545),
    (8955486226506,8955486226527)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(506766269719,506766269732),
    (3473840641162,3473840641232),
    (3174304101681,3174304101751)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000010000111 : RayRectangle := box_00100001000011.half false true

private def box_0010000100001110 : RayRectangle := box_001000010000111.half false false

private theorem check_0010000100001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100001110 :=
  adaptiveCornerCheck_omitted (r:=box_0010000100001110) (main:=1) ![⟨(7360892834273,7360892834291),
    (8955486226506,8955486226527),
    (8905968063341,8905968063362)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(569926980189,569926980203),
    (3569670374969,3569670375039),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000100001111 : RayRectangle := box_001000010000111.half false true

private def box_00100001000011110 : RayRectangle := box_0010000100001111.half true false

private def pw165 := cornerPower qLo qHi (105/128:ℚ) (7305676926959,7305676926977) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (358653/33554432:ℚ) (7514833578,7514833582) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (33457923/33554432:ℚ) (9954451794270,9954451794273) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (27621629/33554432:ℚ) (7346317794979,7346317794998) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (5670659/33554432:ℚ) (597344025171,597344025185) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw165,pw108,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (3341/262144:ℚ) (9931834774,9931834778) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (261875/262144:ℚ) (9983740732865,9983740732869) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (215309/262144:ℚ) (7320167024980,7320167024998) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (43763/262144:ℚ) (585865747326,585865747340) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw165,pw170,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (252559/16777216:ℚ) (12931009123,12931009127) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (16721265/16777216:ℚ) (9947194041266,9947194041269) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (13687439/16777216:ℚ) (7242574338695,7242574338714) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (2893169/16777216:ℚ) (616772593817,616772593832) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw98,pw170,![pw175,pw176,pw177,pw178]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-105/128:ℚ) (-13/16:ℚ) pw107.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-105/128:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw179 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw179.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw179 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001000011110 : Fin 3 → ℚ := ![(30503/65536:ℚ), (9199623/16777216:ℚ), (-262599/65536:ℚ)]

private def mixed_00100001000011110 : ℚ := (-617/128:ℚ)

private def form_00100001000011110 : CornerBilinear := cornerBilinearOf 1 shift_00100001000011110 mixed_00100001000011110

private theorem check_00100001000011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001000011110) (cross:=mixed_00100001000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001000011110) (ps:=profiles) box_00100001000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt30 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw35,pw128,pw65] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_00100001000011111 : RayRectangle := box_0010000100001111.half true true

private theorem check_00100001000011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000011111 :=
  adaptiveCornerCheck_omitted (r:=box_00100001000011111) (main:=1) ![⟨(7250614611919,7250614611938),
    (8905968063341,8905968063362),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(602523502976,602523502991),
    (3616906265122,3616906265192),
    (3473840641162,3473840641232)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000100001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100001111 :=
  adaptiveCornerCheck_split box_0010000100001111 true check_00100001000011110 check_00100001000011111

private theorem check_001000010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010000111 :=
  adaptiveCornerCheck_split box_001000010000111 false check_0010000100001110 check_0010000100001111

private theorem check_00100001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000011 :=
  adaptiveCornerCheck_split box_00100001000011 false check_001000010000110 check_001000010000111

private theorem check_0010000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100001 :=
  adaptiveCornerCheck_split box_0010000100001 true check_00100001000010 check_00100001000011

private theorem check_001000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010000 :=
  adaptiveCornerCheck_split box_001000010000 false check_0010000100000 check_0010000100001

private def box_001000010001 : RayRectangle := box_00100001000.half true true

private theorem check_001000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010001 :=
  adaptiveCornerCheck_omitted (r:=box_001000010001) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(407724319354,407724319366),
    (3569670374969,3569670375039),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001000 :=
  adaptiveCornerCheck_split box_00100001000 true check_001000010000 check_001000010001

private def box_00100001001 : RayRectangle := box_0010000100.half false true

private def box_001000010010 : RayRectangle := box_00100001001.half true false

private def box_0010000100100 : RayRectangle := box_001000010010.half false false

private def box_00100001001000 : RayRectangle := box_0010000100100.half true false

private def pw180 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (151153/8388608:ℚ) (17194616715,17194616719) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (8237455/8388608:ℚ) (9715917010178,9715917010183) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (6704753/8388608:ℚ) (7010869261991,7010869262011) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (1683855/8388608:ℚ) (784640271590,784640271607) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw180,pw115,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (757943/33554432:ℚ) (24602094132,24602094136) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (33058633/33554432:ℚ) (9766820740669,9766820740674) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (26710199/33554432:ℚ) (6965838126103,6965838126123) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (6582089/33554432:ℚ) (756518395090,756518395106) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw180,pw108,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw189.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw146.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw146 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001001000 : Fin 3 → ℚ := ![(108685/262144:ℚ), (4249827/8388608:ℚ), (-456509/131072:ℚ)]

private def mixed_00100001001000 : ℚ := (-8685/2048:ℚ)

private def form_00100001001000 : CornerBilinear := cornerBilinearOf 1 shift_00100001001000 mixed_00100001001000

private theorem check_00100001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001001000) (cross:=mixed_00100001001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001001000) (ps:=profiles) box_00100001001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt30 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw35,pw128,pw59] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_00100001001001 : RayRectangle := box_0010000100100.half true true

private def pw190 := cornerPower qLo qHi (578519/33554432:ℚ) (16033413301,16033413305) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (33500201/33554432:ℚ) (9974395793427,9974395793430) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (27317207/33554432:ℚ) (7218405850707,7218405850726) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (5712937/33554432:ℚ) (604418096647,604418096662) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw98,pw90,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (57295/2097152:ℚ) (33257548423,33257548427) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (2072625/2097152:ℚ) (9815267646919,9815267646923) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1662927/2097152:ℚ) (6923160029353,6923160029373) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (401457/2097152:ℚ) (727798889786,727798889802) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw180,pw90,![pw194,pw195,pw196,pw197]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw179.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw179 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001001001 : Fin 3 → ℚ := ![(213913/524288:ℚ), (8418675/16777216:ℚ), (-187765/65536:ℚ)]

private def mixed_00100001001001 : ℚ := (-13913/4096:ℚ)

private def form_00100001001001 : CornerBilinear := cornerBilinearOf 1 shift_00100001001001 mixed_00100001001001

private theorem check_00100001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001001001) (cross:=mixed_00100001001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001001001) (ps:=profiles) box_00100001001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt36 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw35,pw128,pw59] (by decide +kernel) (gx:=gap21Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_0010000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100100 :=
  adaptiveCornerCheck_split box_0010000100100 true check_00100001001000 check_00100001001001

private def box_0010000100101 : RayRectangle := box_001000010010.half false true

private def pw198 := cornerPower qLo qHi (319745/8388608:ℚ) (56379169991,56379169996) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (8199935/8388608:ℚ) (9645869412363,9645869412368) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (6480129/8388608:ℚ) (6642258902229,6642258902251) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1777407/8388608:ℚ) (854848184354,854848184371) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw22,pw90,![pw198,pw199,pw200,pw201]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := 4*(pw108.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw108 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000100101 : Fin 3 → ℚ := ![(91419/262144:ℚ), (3818177/8388608:ℚ), (-285107/131072:ℚ)]

private def mixed_0010000100101 : ℚ := (-10405/4096:ℚ)

private def form_0010000100101 : CornerBilinear := cornerBilinearOf 1 shift_0010000100101 mixed_0010000100101

private theorem check_0010000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000100101) (cross:=mixed_0010000100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000100101) (ps:=profiles) box_0010000100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt37 pt23 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw35,pw107,pw33] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_001000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010010 :=
  adaptiveCornerCheck_split box_001000010010 false check_0010000100100 check_0010000100101

private def box_001000010011 : RayRectangle := box_00100001001.half true true

private def box_0010000100110 : RayRectangle := box_001000010011.half false false

private def box_00100001001100 : RayRectangle := box_0010000100110.half false false

private def box_001000010011000 : RayRectangle := box_00100001001100.half true false

private def box_0010000100110000 : RayRectangle := box_001000010011000.half false false

private def box_00100001001100000 : RayRectangle := box_0010000100110000.half true false

private def box_001000010011000000 : RayRectangle := box_00100001001100000.half false false

private theorem check_001000010011000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010011000000 :=
  adaptiveCornerCheck_omitted (r:=box_001000010011000000) (main:=1) ![⟨(7168309791717,7168309791736),
    (8856253776909,8856253776931),
    (8831322254306,8831322254329)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(16532833861,16532833865),
    (877914951986,877914952028),
    (1000325106974,1000325107019)⟩,⟨(613537095697,613537095711),
    (3616906265122,3616906265192),
    (3521986769428,3521986769498)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000010011000001 : RayRectangle := box_00100001001100000.half false true

private def pw202 := cornerPower qLo qHi (207/256:ℚ) (7140951979068,7140951979087) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (619169/33554432:ℚ) (17855377322,17855377326) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (33459551/33554432:ℚ) (9955219505588,9955219505591) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (27226785/33554432:ℚ) (7180572287042,7180572287061) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (5803359/33554432:ℚ) (619650646031,619650646046) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw202,pw90,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (695183/33554432:ℚ) (21452440182,21452440186) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (33514609/33554432:ℚ) (9981195912230,9981195912233) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (27171727/33554432:ℚ) (7157571372422,7157571372441) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (5727345/33554432:ℚ) (606835899230,606835899244) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw202,pw207,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (103/128:ℚ) (7086352276654,7086352276674) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (660329/33554432:ℚ) (19772909696,19772909699) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (33418391/33554432:ℚ) (9935816510303,9935816510307) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (27136873/33554432:ℚ) (7143024920783,7143024920802) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (5893271/33554432:ℚ) (634935576838,634935576852) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw212,pw90,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (737187/33554432:ℚ) (23542859229,23542859233) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (33472605/33554432:ℚ) (9961376133161,9961376133164) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (27082659/33554432:ℚ) (7120420213093,7120420213112) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (5816413/33554432:ℚ) (621861273747,621861273761) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw212,pw207,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower (2-qHi) (2-qLo) (128/103:ℚ) (10943802026648,10943802026677) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-207/256:ℚ) (-103/128:ℚ) pw221.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-207/256:ℚ):ℝ) ((-103/128:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw221 (B:=(103/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw109.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010011000001 : Fin 3 → ℚ := ![(3469/8192:ℚ), (8640815/16777216:ℚ), (-92593/32768:ℚ)]

private def mixed_001000010011000001 : ℚ := (-211/64:ℚ)

private def form_001000010011000001 : CornerBilinear := cornerBilinearOf 1 shift_001000010011000001 mixed_001000010011000001

private theorem check_001000010011000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010011000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010011000001) (cross:=mixed_001000010011000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010011000001) (ps:=profiles) box_001000010011000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw35,pw107,pw65] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_00100001001100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001100000 :=
  adaptiveCornerCheck_split box_00100001001100000 false check_001000010011000000 check_001000010011000001

private def box_00100001001100001 : RayRectangle := box_0010000100110000.half true true

private theorem check_00100001001100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100001001100001) (main:=1) ![⟨(7140951979068,7140951979087),
    (8856253776909,8856253776931),
    (8806340693318,8806340693342)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(602523502976,602523502991),
    (3616906265122,3616906265192),
    (3473840641162,3473840641232)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000100110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100110000 :=
  adaptiveCornerCheck_split box_0010000100110000 true check_00100001001100000 check_00100001001100001

private def box_0010000100110001 : RayRectangle := box_001000010011000.half false true

private def pw222 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (815435/33554432:ℚ) (27624795780,27624795784) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (33525429/33554432:ℚ) (9986303733358,9986303733361) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (27029835/33554432:ℚ) (7098420515754,7098420515773) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (5738165/33554432:ℚ) (608653941653,608653941668) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw212,pw222,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (51/64:ℚ) (6977617654195,6977617654214) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (372041/16777216:ℚ) (23892820280,23892820284) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (16667319/16777216:ℚ) (9896378152876,9896378152880) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (13479241/16777216:ℚ) (7068743926051,7068743926071) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (3035831/16777216:ℚ) (665666633259,665666633274) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw227,pw90,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (112773/4194304:ℚ) (32425604338,32425604342) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (4179835/4194304:ℚ) (9945379083340,9945379083343) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (3356805/4194304:ℚ) (7025553873321,7025553873341) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (739195/4194304:ℚ) (638403662074,638403662089) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw227,pw222,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-103/128:ℚ) (-51/64:ℚ) pw236.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-103/128:ℚ):ℝ) ((-51/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw236 (B:=(51/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw109.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000100110001 : Fin 3 → ℚ := ![(53311/131072:ℚ), (2104429/4194304:ℚ), (-166311/65536:ℚ)]

private def mixed_0010000100110001 : ℚ := (-749/256:ℚ)

private def form_0010000100110001 : CornerBilinear := cornerBilinearOf 1 shift_0010000100110001 mixed_0010000100110001

private theorem check_0010000100110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000100110001) (cross:=mixed_0010000100110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000100110001) (ps:=profiles) box_0010000100110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw35,pw107,pw65] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_001000010011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010011000 :=
  adaptiveCornerCheck_split box_001000010011000 false check_0010000100110000 check_0010000100110001

private def box_001000010011001 : RayRectangle := box_00100001001100.half true true

private def box_0010000100110010 : RayRectangle := box_001000010011001.half false false

private theorem check_0010000100110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100110010 :=
  adaptiveCornerCheck_omitted (r:=box_0010000100110010) (main:=1) ![⟨(7140951979068,7140951979087),
    (8856253776909,8856253776931),
    (8806340693318,8806340693342)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(569926980189,569926980203),
    (3569670374969,3569670375039),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000100110011 : RayRectangle := box_001000010011001.half false true

private def box_00100001001100110 : RayRectangle := box_0010000100110011.half true false

private def box_001000010011001100 : RayRectangle := box_00100001001100110.half false false

private theorem check_001000010011001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010011001100 :=
  adaptiveCornerCheck_omitted (r:=box_001000010011001100) (main:=1) ![⟨(7059110464605,7059110464625),
    (8806340693318,8806340693342),
    (8781308749876,8781308749899)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(29611959643,29611959648),
    (1112907909340,1112907909388),
    (1217925126736,1217925126785)⟩,⟨(613537095697,613537095711),
    (3616906265122,3616906265192),
    (3521986769428,3521986769498)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000010011001101 : RayRectangle := box_00100001001100110.half false true

private def pw237 := cornerPower qLo qHi (205/256:ℚ) (7031907397361,7031907397381) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (429307/16777216:ℚ) (29978913856,29978913860) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (16741125/16777216:ℚ) (9965925884360,9965925884363) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (13470971/16777216:ℚ) (7061871289697,7061871289716) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2913029/16777216:ℚ) (623496470568,623496470582) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw237,pw222,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (469401/16777216:ℚ) (34536193148,34536193152) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (16766567/16777216:ℚ) (9989941637513,9989941637516) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (13445529/16777216:ℚ) (7040743644018,7040743644038) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (2872935/16777216:ℚ) (609949805991,609949806005) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw237,pw242,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (491509/16777216:ℚ) (37149574650,37149574655) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (16744459/16777216:ℚ) (9969071769748,9969071769751) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (13402101/16777216:ℚ) (7004734001761,7004734001781) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2916363/16777216:ℚ) (624627878217,624627878231) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw227,pw242,![pw247,pw248,pw249,pw250]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-205/256:ℚ) (-51/64:ℚ) pw236.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-205/256:ℚ):ℝ) ((-51/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw236 (B:=(51/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw251 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw251.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw251 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010011001101 : Fin 3 → ℚ := ![(12921/32768:ℚ), (2065615/4194304:ℚ), (-73541/32768:ℚ)]

private def mixed_001000010011001101 : ℚ := (-323/128:ℚ)

private def form_001000010011001101 : CornerBilinear := cornerBilinearOf 1 shift_001000010011001101 mixed_001000010011001101

private theorem check_001000010011001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010011001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010011001101) (cross:=mixed_001000010011001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010011001101) (ps:=profiles) box_001000010011001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw35,pw107,pw65] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_00100001001100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001100110 :=
  adaptiveCornerCheck_split box_00100001001100110 false check_001000010011001100 check_001000010011001101

private def box_00100001001100111 : RayRectangle := box_0010000100110011.half true true

private theorem check_00100001001100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001100111 :=
  adaptiveCornerCheck_omitted (r:=box_00100001001100111) (main:=1) ![⟨(7031907397361,7031907397381),
    (8806340693318,8806340693342),
    (8756226075852,8756226075877)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(602523502976,602523502991),
    (3616906265122,3616906265192),
    (3473840641162,3473840641232)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000100110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100110011 :=
  adaptiveCornerCheck_split box_0010000100110011 true check_00100001001100110 check_00100001001100111

private theorem check_001000010011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010011001 :=
  adaptiveCornerCheck_split box_001000010011001 false check_0010000100110010 check_0010000100110011

private theorem check_00100001001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001100 :=
  adaptiveCornerCheck_split box_00100001001100 true check_001000010011000 check_001000010011001

private def box_00100001001101 : RayRectangle := box_0010000100110.half false true

private def box_001000010011010 : RayRectangle := box_00100001001101.half true false

private def pw252 := cornerPower qLo qHi (1080063/33554432:ℚ) (43127986951,43127986956) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (33260801/33554432:ℚ) (9861657167913,9861657167917) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (26508031/33554432:ℚ) (6882457691741,6882457691761) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (6259969/33554432:ℚ) (698683801873,698683801889) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw180,pw222,![pw252,pw253,pw254,pw255]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-51/64:ℚ) (-25/32:ℚ) pw189.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-51/64:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010011010 : Fin 3 → ℚ := ![(24997/65536:ℚ), (4039691/8388608:ℚ), (-294321/131072:ℚ)]

private def mixed_001000010011010 : ℚ := (-5241/2048:ℚ)

private def form_001000010011010 : CornerBilinear := cornerBilinearOf 1 shift_001000010011010 mixed_001000010011010

private theorem check_001000010011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010011010) (cross:=mixed_001000010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010011010) (ps:=profiles) box_001000010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt37 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw35,pw107,pw59] (by decide +kernel) (gx:=gap32Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_001000010011011 : RayRectangle := box_00100001001101.half true true

private def pw256 := cornerPower qLo qHi (1064917/33554432:ℚ) (42173349174,42173349178) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (33538091/33554432:ℚ) (9992282336102,9992282336105) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (26755029/33554432:ℚ) (6984377585940,6984377585959) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (5750827/33554432:ℚ) (610784035924,610784035938) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw227,pw56,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (1247315/33554432:ℚ) (54182897692,54182897697) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (33355693/33554432:ℚ) (9906287270701,9906287270705) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (26413139/33554432:ℚ) (6843449169490,6843449169511) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (6092717/33554432:ℚ) (669329013973,669329013989) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw180,pw56,![pw260,pw261,pw262,pw263]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw251.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw251 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010011011 : Fin 3 → ℚ := ![(48911/131072:ℚ), (7982809/16777216:ℚ), (-131065/65536:ℚ)]

private def mixed_001000010011011 : ℚ := (-4519/2048:ℚ)

private def form_001000010011011 : CornerBilinear := cornerBilinearOf 1 shift_001000010011011 mixed_001000010011011

private theorem check_001000010011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010011011) (cross:=mixed_001000010011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010011011) (ps:=profiles) box_001000010011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw35,pw107,pw65] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_00100001001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001101 :=
  adaptiveCornerCheck_split box_00100001001101 true check_001000010011010 check_001000010011011

private theorem check_0010000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100110 :=
  adaptiveCornerCheck_split box_0010000100110 false check_00100001001100 check_00100001001101

private def box_0010000100111 : RayRectangle := box_001000010011.half false true

private def pw264 := cornerPower qLo qHi (1625283/33554432:ℚ) (82424852797,82424852802) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (32977725/33554432:ℚ) (9728961867025,9728961867030) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (25742531/33554432:ℚ) (6570114833813,6570114833835) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (6763325/33554432:ℚ) (789798880103,789798880119) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw22,pw56,![pw264,pw265,pw266,pw267]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw109.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000100111 : Fin 3 → ℚ := ![(22217/65536:ℚ), (7527291/16777216:ℚ), (-461151/262144:ℚ)]

private def mixed_0010000100111 : ℚ := (-3927/2048:ℚ)

private def form_0010000100111 : CornerBilinear := cornerBilinearOf 1 shift_0010000100111 mixed_0010000100111

private theorem check_0010000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000100111) (cross:=mixed_0010000100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000100111) (ps:=profiles) box_0010000100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt51 pt38 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw35,pw107,pw59] (by decide +kernel) (gx:=gap24Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_001000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010011 :=
  adaptiveCornerCheck_split box_001000010011 false check_0010000100110 check_0010000100111

private theorem check_00100001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001001 :=
  adaptiveCornerCheck_split box_00100001001 true check_001000010010 check_001000010011

private theorem check_0010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100 :=
  adaptiveCornerCheck_split box_0010000100 false check_00100001000 check_00100001001

private def box_0010000101 : RayRectangle := box_001000010.half true true

private def box_00100001010 : RayRectangle := box_0010000101.half false false

private theorem check_00100001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001010 :=
  adaptiveCornerCheck_omitted (r:=box_00100001010) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100001011 : RayRectangle := box_0010000101.half false true

private def box_001000010110 : RayRectangle := box_00100001011.half false false

private def box_0010000101100 : RayRectangle := box_001000010110.half true false

private def box_00100001011000 : RayRectangle := box_0010000101100.half false false

private theorem check_00100001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001011000 :=
  adaptiveCornerCheck_omitted (r:=box_00100001011000) (main:=1) ![⟨(7086352276654,7086352276674),
    (8856253776909,8856253776931),
    (8756226075852,8756226075877)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(527515193131,527515193144),
    (3569670374969,3569670375039),
    (3174304101681,3174304101751)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100001011001 : RayRectangle := box_0010000101100.half false true

private def box_001000010110010 : RayRectangle := box_00100001011001.half true false

private def box_0010000101100100 : RayRectangle := box_001000010110010.half false false

private theorem check_0010000101100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101100100 :=
  adaptiveCornerCheck_omitted (r:=box_0010000101100100) (main:=1) ![⟨(6923483362329,6923483362349),
    (8756226075852,8756226075877),
    (8705907122863,8705907122888)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(49598501587,49598501592),
    (1316872427980,1316872428031),
    (1500487660462,1500487660517)⟩,⟨(613537095697,613537095711),
    (3663708456019,3663708456089),
    (3473840641162,3473840641232)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000101100101 : RayRectangle := box_001000010110010.half false true

private def pw268 := cornerPower qLo qHi (101/128:ℚ) (6869504839134,6869504839154) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (1155509/33554432:ℚ) (47999533251,47999533255) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (33447499/33554432:ℚ) (9949536696213,9949536696216) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (26583477/33554432:ℚ) (6913530644599,6913530644619) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (5922379/33554432:ℚ) (639913304344,639913304359) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw268,pw56,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (662125/16777216:ℚ) (59574647782,59574647787) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (16770451/16777216:ℚ) (9993609782035,9993609782038) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (13245037/16777216:ℚ) (6875069591308,6875069591328) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (2876819/16777216:ℚ) (611257295370,611257295385) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw268,pw273,![pw274,pw275,pw276,pw277]⟩

private def pw278 := cornerPower qLo qHi (1417969/33554432:ℚ) (66394136343,66394136348) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (33447183/33554432:ℚ) (9949387710686,9949387710689) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (26321649/33554432:ℚ) (6805916692183,6805916692203) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (5922063/33554432:ℚ) (639859188524,639859188539) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw180,pw273,![pw278,pw279,pw280,pw281]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-101/128:ℚ) (-25/32:ℚ) pw189.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-101/128:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw189 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw91.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000101100101 : Fin 3 → ℚ := ![(23459/65536:ℚ), (7797117/16777216:ℚ), (-115441/65536:ℚ)]

private def mixed_0010000101100101 : ℚ := (-1913/1024:ℚ)

private def form_0010000101100101 : CornerBilinear := cornerBilinearOf 1 shift_0010000101100101 mixed_0010000101100101

private theorem check_0010000101100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000101100101) (cross:=mixed_0010000101100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000101100101) (ps:=profiles) box_0010000101100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt51 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw35,pw107,pw65] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_001000010110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010110010 :=
  adaptiveCornerCheck_split box_001000010110010 false check_0010000101100100 check_0010000101100101

private def box_001000010110011 : RayRectangle := box_00100001011001.half true true

private theorem check_001000010110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010110011 :=
  adaptiveCornerCheck_omitted (r:=box_001000010110011) (main:=1) ![⟨(6869504839134,6869504839154),
    (8756226075852,8756226075877),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(591583715176,591583715190),
    (3663708456019,3663708456089),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001011001 :=
  adaptiveCornerCheck_split box_00100001011001 true check_001000010110010 check_001000010110011

private theorem check_0010000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101100 :=
  adaptiveCornerCheck_split box_0010000101100 false check_00100001011000 check_00100001011001

private def box_0010000101101 : RayRectangle := box_001000010110.half true true

private theorem check_0010000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101101 :=
  adaptiveCornerCheck_omitted (r:=box_0010000101101) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(486326261651,486326261664),
    (3569670374969,3569670375039),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010110 :=
  adaptiveCornerCheck_split box_001000010110 true check_0010000101100 check_0010000101101

private def box_001000010111 : RayRectangle := box_00100001011.half false true

private def box_0010000101110 : RayRectangle := box_001000010111.half true false

private def box_00100001011100 : RayRectangle := box_0010000101110.half false false

private def box_001000010111000 : RayRectangle := box_00100001011100.half true false

private def pw282 := cornerPower qLo qHi (49/64:ℚ) (6548922897766,6548922897788) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (1434275/33554432:ℚ) (67608322755,67608322760) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (33168733/33554432:ℚ) (9818426393800,9818426393804) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (26075811/33554432:ℚ) (6705443081293,6705443081314) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (6430045/33554432:ℚ) (729008409872,729008409888) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw282,pw56,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (402103/8388608:ℚ) (81072884369,81072884374) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (8314185/8388608:ℚ) (9859748837076,9859748837080) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (6496951/8388608:ℚ) (6669608961287,6669608961309) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (1563977/8388608:ℚ) (697965547870,697965547886) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw282,pw273,![pw287,pw288,pw289,pw290]⟩

private def pw291 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-49/64:ℚ) pw291.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-49/64:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw291 (B:=(49/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010111000 : Fin 3 → ℚ := ![(22279/65536:ℚ), (7561117/16777216:ℚ), (-53433/32768:ℚ)]

private def mixed_001000010111000 : ℚ := (-3483/2048:ℚ)

private def form_001000010111000 : CornerBilinear := cornerBilinearOf 1 shift_001000010111000 mixed_001000010111000

private theorem check_001000010111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010111000) (cross:=mixed_001000010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010111000) (ps:=profiles) box_001000010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw35,pw107,pw59] (by decide +kernel) (gx:=gap37Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_001000010111001 : RayRectangle := box_00100001011100.half true true

private def pw292 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (1591623/33554432:ℚ) (79735696933,79735696938) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (33535673/33554432:ℚ) (9991140529663,9991140529666) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (26233159/33554432:ℚ) (6769687447667,6769687447688) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (5748409/33554432:ℚ) (610377050132,610377050147) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw180,pw292,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (446299/8388608:ℚ) (95643697635,95643697641) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (8335525/8388608:ℚ) (9899889576344,9899889576348) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (6475611/8388608:ℚ) (6634920377077,6634920377098) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (1519781/8388608:ℚ) (666963751279,666963751294) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw282,pw292,![pw297,pw298,pw299,pw300]⟩

private def pw301 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw301.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw301 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001000010111001 : Fin 3 → ℚ := ![(87351/262144:ℚ), (7487867/16777216:ℚ), (-99541/65536:ℚ)]

private def mixed_001000010111001 : ℚ := (-1565/1024:ℚ)

private def form_001000010111001 : CornerBilinear := cornerBilinearOf 1 shift_001000010111001 mixed_001000010111001

private theorem check_001000010111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000010111001) (cross:=mixed_001000010111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000010111001) (ps:=profiles) box_001000010111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw35,pw107,pw65] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_00100001011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001011100 :=
  adaptiveCornerCheck_split box_00100001011100 true check_001000010111000 check_001000010111001

private def box_00100001011101 : RayRectangle := box_0010000101110.half false true

private def pw302 := cornerPower qLo qHi (247765/4194304:ℚ) (112897273804,112897273810) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (4143147/4194304:ℚ) (9807376407295,9807376407300) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (3196885/4194304:ℚ) (6502506434284,6502506434306) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (800811/4194304:ℚ) (724779858078,724779858094) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw22,pw292,![pw302,pw303,pw304,pw305]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (-49/64:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-49/64:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw91.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001011101 : Fin 3 → ℚ := ![(10371/32768:ℚ), (7265159/16777216:ℚ), (-378661/262144:ℚ)]

private def mixed_00100001011101 : ℚ := (-1479/1024:ℚ)

private def form_00100001011101 : CornerBilinear := cornerBilinearOf 1 shift_00100001011101 mixed_00100001011101

private theorem check_00100001011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001011101) (cross:=mixed_00100001011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001011101) (ps:=profiles) box_00100001011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt59 pt52 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw35,pw189,pw59] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_0010000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101110 :=
  adaptiveCornerCheck_split box_0010000101110 false check_00100001011100 check_00100001011101

private def box_0010000101111 : RayRectangle := box_001000010111.half true true

private def box_00100001011110 : RayRectangle := box_0010000101111.half false false

private def box_001000010111100 : RayRectangle := box_00100001011110.half false false

private theorem check_001000010111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010111100 :=
  adaptiveCornerCheck_omitted (r:=box_001000010111100) (main:=1) ![⟨(6708507088709,6708507088730),
    (8655380965571,8655380965596),
    (8604644665766,8604644665792)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(591583715176,591583715190),
    (3663708456019,3663708456089),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001000010111101 : RayRectangle := box_00100001011110.half false true

private def box_0010000101111010 : RayRectangle := box_001000010111101.half true false

private def pw306 := cornerPower qLo qHi (99/128:ℚ) (6655154858678,6655154858699) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (1687971/33554432:ℚ) (87520261215,87520261221) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (33439325/33554432:ℚ) (9945683139196,9945683139199) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (26067363/33554432:ℚ) (6702000205176,6702000205197) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (5914205/33554432:ℚ) (638514028994,638514029009) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw306,pw292,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (1865755/33554432:ℚ) (102574177425,102574177431) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (33523685/33554432:ℚ) (9985480374255,9985480374258) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (25983003/33554432:ℚ) (6667656160150,6667656160171) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (5736421/33554432:ℚ) (608360768452,608360768467) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw306,pw311,![pw312,pw313,pw314,pw315]⟩

private def pw316 := cornerPower qLo qHi (1964363/33554432:ℚ) (111298447669,111298447676) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (33425077/33554432:ℚ) (9938967368093,9938967368097) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (25819467/33554432:ℚ) (6601264228968,6601264228989) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (5899957/33554432:ℚ) (636077673011,636077673026) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw282,pw311,![pw316,pw317,pw318,pw319]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (-99/128:ℚ) (-49/64:ℚ) pw291.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-99/128:ℚ):ℝ) ((-49/64:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw291 (B:=(49/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw320 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw320.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw320 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010000101111010 : Fin 3 → ℚ := ![(42145/131072:ℚ), (459511/1048576:ℚ), (-183629/131072:ℚ)]

private def mixed_0010000101111010 : ℚ := (-1383/1024:ℚ)

private def form_0010000101111010 : CornerBilinear := cornerBilinearOf 1 shift_0010000101111010 mixed_0010000101111010

private theorem check_0010000101111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010000101111010) (cross:=mixed_0010000101111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010000101111010) (ps:=profiles) box_0010000101111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt59 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw35,pw189,pw65] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_0010000101111011 : RayRectangle := box_001000010111101.half true true

private theorem check_0010000101111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101111011 :=
  adaptiveCornerCheck_omitted (r:=box_0010000101111011) (main:=1) ![⟨(6601960017998,6601960018019),
    (8604644665766,8604644665792),
    (8553695213410,8553695213437)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(613537095697,613537095711),
    (3663708456019,3663708456089),
    (3473840641162,3473840641232)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000010111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010111101 :=
  adaptiveCornerCheck_split box_001000010111101 true check_0010000101111010 check_0010000101111011

private theorem check_00100001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001011110 :=
  adaptiveCornerCheck_split box_00100001011110 false check_001000010111100 check_001000010111101

private def box_00100001011111 : RayRectangle := box_0010000101111.half false true

private def pw321 := cornerPower qLo qHi (2145693/33554432:ℚ) (128016463072,128016463079) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (33505891/33554432:ℚ) (9977081088508,9977081088511) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (25738653/33554432:ℚ) (6568546171814,6568546171835) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (5718627/33554432:ℚ) (605372508357,605372508372) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw282,pw57,![pw321,pw322,pw323,pw324]⟩

private def pw325 := cornerPower qLo qHi (2347557/33554432:ℚ) (147623782839,147623782846) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (33304027/33554432:ℚ) (9881978223154,9881978223158) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (25416229/33554432:ℚ) (6438609153653,6438609153675) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (6041051/33554432:ℚ) (660355289776,660355289791) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw22,pw57,![pw325,pw326,pw327,pw328]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw320.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw320 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100001011111 : Fin 3 → ℚ := ![(10005/32768:ℚ), (7150415/16777216:ℚ), (-340413/262144:ℚ)]

private def mixed_00100001011111 : ℚ := (-1235/1024:ℚ)

private def form_00100001011111 : CornerBilinear := cornerBilinearOf 1 shift_00100001011111 mixed_00100001011111

private theorem check_00100001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100001011111) (cross:=mixed_00100001011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100001011111) (ps:=profiles) box_00100001011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt64 pt60 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw35,pw189,pw59] (by decide +kernel) (gx:=gap39Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_0010000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101111 :=
  adaptiveCornerCheck_split box_0010000101111 false check_00100001011110 check_00100001011111

private theorem check_001000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010111 :=
  adaptiveCornerCheck_split box_001000010111 true check_0010000101110 check_0010000101111

private theorem check_00100001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001011 :=
  adaptiveCornerCheck_split box_00100001011 false check_001000010110 check_001000010111

private theorem check_0010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101 :=
  adaptiveCornerCheck_split box_0010000101 false check_00100001010 check_00100001011

private theorem check_001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_split box_001000010 true check_0010000100 check_0010000101

private def box_001000011 : RayRectangle := box_00100001.half true true

private def box_0010000110 : RayRectangle := box_001000011.half false false

private theorem check_0010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000110 :=
  adaptiveCornerCheck_omitted (r:=box_0010000110) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000111 : RayRectangle := box_001000011.half false true

private def box_00100001110 : RayRectangle := box_0010000111.half true false

private theorem check_00100001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001110 :=
  adaptiveCornerCheck_omitted (r:=box_00100001110) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(446386514298,446386514310),
    (3756064194031,3756064194101),
    (2504042796019,2504042796085)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100001111 : RayRectangle := box_0010000111.half true true

private theorem check_00100001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001111 :=
  adaptiveCornerCheck_omitted (r:=box_00100001111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(299723761657,299723761667),
    (3376097236044,3376097236114),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000111 :=
  adaptiveCornerCheck_split box_0010000111 true check_00100001110 check_00100001111

private theorem check_001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_split box_001000011 false check_0010000110 check_0010000111

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def pw329 := cornerPower qLo qHi (67413/1048576:ℚ) (129107812697,129107812704) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (1112235/1048576:ℚ) (10979175344222,10979175344232) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (984917/1048576:ℚ) (9055002544142,9055002544151) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw329,pw330,pw331,pw329]⟩

private def pw332 := cornerPower qLo qHi (1300711/8388608:ℚ) (521144852848,521144852862) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (9185049/8388608:ℚ) (11546069643800,11546069643814) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (7592167/8388608:ℚ) (8537541942892,8537541942904) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw332,pw333,pw334,pw332]⟩

private def pw335 := cornerPower qLo qHi (1851445/16777216:ℚ) (303990143006,303990143016) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (17022923/16777216:ℚ) (10233114455648,10233114455653) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (14434357/16777216:ℚ) (7878914009499,7878914009515) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (245707/16777216:ℚ) (12379398232,12379398236) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw47,pw31,![pw335,pw336,pw337,pw338]⟩

private def pw339 := cornerPower qLo qHi (3449277/16777216:ℚ) (814973939677,814973939693) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (17522243/16777216:ℚ) (10712921684141,10712921684149) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (13935037/16777216:ℚ) (7451322626221,7451322626239) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (1352125/16777216:ℚ) (184723297984,184723297992) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw47,pw13,![pw339,pw340,pw341,pw342]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw15.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw58.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100010 : Fin 3 → ℚ := ![(350757/1048576:ℚ), (1625131/4194304:ℚ), (-537191/524288:ℚ)]

private def mixed_00100010 : ℚ := (-37509/65536:ℚ)

private def form_00100010 : CornerBilinear := cornerBilinearOf 1 shift_00100010 mixed_00100010

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010) (cross:=mixed_00100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010) (ps:=profiles) box_00100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw18,pw66,pw139] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_00100011 : RayRectangle := box_0010001.half false true

private theorem check_00100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_omitted (r:=box_00100011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half false false

private def box_00100100000 : RayRectangle := box_0010010000.half true false

private def pw343 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (211701/4194304:ℚ) (87983958382,87983958388) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (3982603/4194304:ℚ) (9211908507277,9211908507286) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (3095285/4194304:ℚ) (6178022972700,6178022972723) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (1099019/4194304:ℚ) (1197013658199,1197013658219) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw343,pw115,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (1211315/16777216:ℚ) (155175897137,155175897144) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (16090189/16777216:ℚ) (9358776189514,9358776189521) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (12221363/16777216:ℚ) (6052137135996,6052137136019) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (4031565/16777216:ℚ) (1043561256937,1043561256956) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw343,pw56,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw352.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw352 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := 4*(pw90.cert.values.hi)

private theorem gap47 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_uniform pw90 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100000 : Fin 3 → ℚ := ![(150515/524288:ℚ), (3430301/8388608:ℚ), (-752545/524288:ℚ)]

private def mixed_00100100000 : ℚ := (-49801/32768:ℚ)

private def form_00100100000 : CornerBilinear := cornerBilinearOf 1 shift_00100100000 mixed_00100100000

private theorem check_00100100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100000) (cross:=mixed_00100100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100000) (ps:=profiles) box_00100100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt52 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw35,pw189,pw93] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_00100100001 : RayRectangle := box_0010010000.half true true

private def pw353 := cornerPower qLo qHi (1589925/16777216:ℚ) (238802743111,238802743120) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (16235867/16777216:ℚ) (9493429790384,9493429790390) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (12075685/16777216:ℚ) (5938195405959,5938195405983) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (3652955/16777216:ℚ) (892555114835,892555114852) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw343,pw57,![pw353,pw354,pw355,pw356]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw91.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100001 : Fin 3 → ℚ := ![(286175/1048576:ℚ), (6725395/16777216:ℚ), (-308669/262144:ℚ)]

private def mixed_00100100001 : ℚ := (-17473/16384:ℚ)

private def form_00100100001 : CornerBilinear := cornerBilinearOf 1 shift_00100100001 mixed_00100100001

private theorem check_00100100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100001) (cross:=mixed_00100100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100001) (ps:=profiles) box_00100100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt65 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw35,pw189,pw33] (by decide +kernel) (gx:=gap46Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_0010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_split box_0010010000 true check_00100100000 check_00100100001

private def box_0010010001 : RayRectangle := box_001001000.half false true

private def pw357 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (1249537/16777216:ℚ) (163007887445,163007887453) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (15527679/16777216:ℚ) (8845534858464,8845534858474) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (11735297/16777216:ℚ) (5675092060979,5675092061004) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (5041919/16777216:ℚ) (1487486350247,1487486350269) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw357,pw115,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (4045431/33554432:ℚ) (349751898531,349751898542) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (31606153/33554432:ℚ) (9095476212857,9095476212866) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (22919799/33554432:ℚ) (5465460435897,5465460435922) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (8537481/33554432:ℚ) (1142526721495,1142526721515) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw357,pw57,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap49Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw366.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw366 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := 4*(pw56.cert.values.hi)

private theorem gap50 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_uniform pw56 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010001 : Fin 3 → ℚ := ![(121555/524288:ℚ), (3111741/8388608:ℚ), (-1098931/1048576:ℚ)]

private def mixed_0010010001 : ℚ := (-60115/65536:ℚ)

private def form_0010010001 : CornerBilinear := cornerBilinearOf 1 shift_0010010001 mixed_0010010001

private theorem check_0010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010001) (cross:=mixed_0010010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010001) (ps:=profiles) box_0010010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw66,pw32,pw60] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private theorem check_001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 false check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private def box_0010010010 : RayRectangle := box_001001001.half false false

private def box_00100100100 : RayRectangle := box_0010010010.half false false

private def box_001001001000 : RayRectangle := box_00100100100.half true false

private def box_0010010010000 : RayRectangle := box_001001001000.half false false

private def box_00100100100000 : RayRectangle := box_0010010010000.half true false

private def pw367 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (2720207/33554432:ℚ) (186453884607,186453884615) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (33455665/33554432:ℚ) (9953387031820,9953387031823) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (25264591/33554432:ℚ) (6377830810875,6377830810897) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (5668401/33554432:ℚ) (596967075528,596967075542) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw22,pw367,![pw368,pw369,pw370,pw371]⟩

private def pw372 := cornerPower qLo qHi (47/64:ℚ) (6130344405266,6130344405289) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (319009/4194304:ℚ) (168520857615,168520857623) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (4137439/4194304:ℚ) (9785969674430,9785969674434) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (3137057/4194304:ℚ) (6310689332008,6310689332031) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (795103/4194304:ℚ) (716608922087,716608922103) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw372,pw57,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (2928639/33554432:ℚ) (209600104791,209600104799) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (33247233/33554432:ℚ) (9855281874153,9855281874157) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (24948735/33554432:ℚ) (6251916488202,6251916488224) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (5984257/33554432:ℚ) (650542574149,650542574164) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw372,pw367,![pw377,pw378,pw379,pw380]⟩

private def pw381 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-47/64:ℚ) pw381.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-47/64:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw381 (B:=(47/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw76.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100100100000 : Fin 3 → ℚ := ![(73297/262144:ℚ), (6855603/16777216:ℚ), (-149261/131072:ℚ)]

private def mixed_00100100100000 : ℚ := (-3917/4096:ℚ)

private def form_00100100100000 : CornerBilinear := cornerBilinearOf 1 shift_00100100100000 mixed_00100100100000

private theorem check_00100100100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100100000) (cross:=mixed_00100100100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100100000) (ps:=profiles) box_00100100100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw35,pw189,pw59] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_00100100100001 : RayRectangle := box_0010010010000.half true true

private theorem check_00100100100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100100100001) (main:=1) ![⟨(6234031151745,6234031151768),
    (8451144436577,8451144436606),
    (8347703019937,8347703019968)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(613537095697,613537095711),
    (3756064194031,3756064194101),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010010000 :=
  adaptiveCornerCheck_split box_0010010010000 true check_00100100100000 check_00100100100001

private def box_0010010010001 : RayRectangle := box_001001001000.half false true

private def pw382 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (3310913/33554432:ℚ) (254590006774,254590006783) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (33389247/33554432:ℚ) (9922086357431,9922086357434) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (24806721/33554432:ℚ) (6195605834217,6195605834240) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (5601983/33554432:ℚ) (585918628119,585918628134) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw372,pw382,![pw383,pw384,pw385,pw386]⟩

private def pw387 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (2759059/33554432:ℚ) (190692351144,190692351152) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (32892525/33554432:ℚ) (9689153351581,9689153351586) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (24779155/33554432:ℚ) (6184697310891,6184697310914) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (6678125/33554432:ℚ) (774087695833,774087695849) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw387,pw57,![pw388,pw389,pw390,pw391]⟩

private def pw392 := cornerPower qLo qHi (440597/4194304:ℚ) (281142552071,281142552081) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (4146923/4194304:ℚ) (9821547039146,9821547039150) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (3062037/4194304:ℚ) (6073173853533,6073173853556) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (739051/4194304:ℚ) (638206559141,638206559156) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw387,pw382,![pw392,pw393,pw394,pw395]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (-47/64:ℚ) (-23/32:ℚ) pw134.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((-47/64:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw76.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010010001 : Fin 3 → ℚ := ![(68909/262144:ℚ), (6660781/16777216:ℚ), (-557725/524288:ℚ)]

private def mixed_0010010010001 : ℚ := (-1719/2048:ℚ)

private def form_0010010010001 : CornerBilinear := cornerBilinearOf 1 shift_0010010010001 mixed_0010010010001

private theorem check_0010010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010010001) (cross:=mixed_0010010010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010010001) (ps:=profiles) box_0010010010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw35,pw32,pw59] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private theorem check_001001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001000 :=
  adaptiveCornerCheck_split box_001001001000 false check_0010010010000 check_0010010010001

private def box_001001001001 : RayRectangle := box_00100100100.half true true

private theorem check_001001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001001 :=
  adaptiveCornerCheck_omitted (r:=box_001001001001) (main:=1) ![⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100100 :=
  adaptiveCornerCheck_split box_00100100100 true check_001001001000 check_001001001001

private def box_00100100101 : RayRectangle := box_0010010010.half false true

private def box_001001001010 : RayRectangle := box_00100100101.half true false

private def pw396 := cornerPower qLo qHi (1979041/16777216:ℚ) (337858320571,337858320582) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (16371039/16777216:ℚ) (9619006304754,9619006304760) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (11940513/16777216:ℚ) (5833187492743,5833187492767) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (3263839/16777216:ℚ) (746630384474,746630384490) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw343,pw382,![pw396,pw397,pw398,pw399]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw352.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw352 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001001010 : Fin 3 → ℚ := ![(128527/524288:ℚ), (402943/1048576:ℚ), (-264637/262144:ℚ)]

private def mixed_001001001010 : ℚ := (-12515/16384:ℚ)

private def form_001001001010 : CornerBilinear := cornerBilinearOf 1 shift_001001001010 mixed_001001001010

private theorem check_001001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001001010) (cross:=mixed_001001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001001010) (ps:=profiles) box_001001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt80 pt72 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw35,pw32,pw59] (by decide +kernel) (gx:=gap55Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_001001001011 : RayRectangle := box_00100100101.half true true

private def pw400 := cornerPower qLo qHi (4309293/33554432:ℚ) (386592473387,386592473398) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (33439443/33554432:ℚ) (9945738765290,9945738765293) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (24232237/33554432:ℚ) (5969740218306,5969740218330) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (5127891/33554432:ℚ) (509295675512,509295675525) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw387,pw31,![pw400,pw401,pw402,pw403]⟩

private def pw404 := cornerPower qLo qHi (2376417/16777216:ℚ) (451531647692,451531647704) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (16497951/16777216:ℚ) (9737462612455,9737462612460) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (11813601/16777216:ℚ) (5735227117474,5735227117498) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (2866463/16777216:ℚ) (607773402254,607773402268) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw343,pw31,![pw404,pw405,pw406,pw407]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw81.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001001011 : Fin 3 → ℚ := ![(121687/524288:ℚ), (793271/2097152:ℚ), (-247817/262144:ℚ)]

private def mixed_001001001011 : ℚ := (-10235/16384:ℚ)

private def form_001001001011 : CornerBilinear := cornerBilinearOf 1 shift_001001001011 mixed_001001001011

private theorem check_001001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001001011) (cross:=mixed_001001001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001001011) (ps:=profiles) box_001001001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt82 pt81 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw35,pw32,pw59] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private theorem check_00100100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100101 :=
  adaptiveCornerCheck_split box_00100100101 true check_001001001010 check_001001001011

private theorem check_0010010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010010 :=
  adaptiveCornerCheck_split box_0010010010 false check_00100100100 check_00100100101

private def box_0010010011 : RayRectangle := box_001001001.half false true

private def pw408 := cornerPower qLo qHi (5657429/33554432:ℚ) (595136664613,595136664627) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (32091307/33554432:ℚ) (9317752815171,9317752815178) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (22434645/33554432:ℚ) (5283234804798,5283234804824) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (6925483/33554432:ℚ) (820021949190,820021949206) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw357,pw31,![pw408,pw409,pw410,pw411]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw76.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010011 : Fin 3 → ℚ := ![(222009/1048576:ℚ), (6078113/16777216:ℚ), (-476781/524288:ℚ)]

private def mixed_0010010011 : ℚ := (-19507/32768:ℚ)

private def form_0010010011 : CornerBilinear := cornerBilinearOf 1 shift_0010010011 mixed_0010010011

private theorem check_0010010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010011) (cross:=mixed_0010010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010011) (ps:=profiles) box_0010010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt83 pt74 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw35,pw32,pw93] (by decide +kernel) (gx:=gap49Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private theorem check_001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_split box_001001001 false check_0010010010 check_0010010011

private theorem check_00100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def pw412 := cornerPower qLo qHi (7527955/33554432:ℚ) (935930993626,935930993644) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (30220781/33554432:ℚ) (8471740309939,8471740309952) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (20110867/33554432:ℚ) (4442552480789,4442552480817) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (9249261/33554432:ℚ) (1297140615809,1297140615830) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw3,pw31,![pw412,pw413,pw414,pw415]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap59Cap : ℚ := 4*(pw57.cert.values.hi)

private theorem gap59 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_uniform pw57 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100101 : Fin 3 → ℚ := ![(122393/2097152:ℚ), (4404347/16777216:ℚ), (-270019/1048576:ℚ)]

private def mixed_00100101 : ℚ := (104233/262144:ℚ)

private def form_00100101 : CornerBilinear := cornerBilinearOf 1 shift_00100101 mixed_00100101

private theorem check_00100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101) (cross:=mixed_00100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101) (ps:=profiles) box_00100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt84 pt25 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw66,pw134,pw67] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half true true

private def box_00100110 : RayRectangle := box_0010011.half false false

private def box_001001100 : RayRectangle := box_00100110.half false false

private theorem check_001001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001100 :=
  adaptiveCornerCheck_omitted (r:=box_001001100) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001001101 : RayRectangle := box_00100110.half false true

private def box_0010011010 : RayRectangle := box_001001101.half true false

private def box_00100110100 : RayRectangle := box_0010011010.half false false

private theorem check_00100110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100110100 :=
  adaptiveCornerCheck_omitted (r:=box_00100110100) (main:=1) ![⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00100110101 : RayRectangle := box_0010011010.half false true

private def pw416 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (5202339/33554432:ℚ) (521064682146,521064682159) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (32546397/33554432:ℚ) (9528050340603,9528050340609) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (23028131/33554432:ℚ) (5506461136668,5506461136693) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (6331997/33554432:ℚ) (711468356974,711468356989) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw416,pw31,![pw417,pw418,pw419,pw420]⟩

private def pw421 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (3422515/16777216:ℚ) (804974734335,804974734352) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (16500429/16777216:ℚ) (9739780835216,9739780835220) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (11286835/16777216:ℚ) (5335219843171,5335219843196) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (2344653/16777216:ℚ) (442003348260,442003348272) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw416,pw421,![pw422,pw423,pw424,pw425]⟩

private def pw426 := cornerPower qLo qHi (3657021/16777216:ℚ) (894130252177,894130252195) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (16265923/16777216:ℚ) (9521299526323,9521299526329) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (10997053/16777216:ℚ) (5119750630772,5119750630798) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (2634435/16777216:ℚ) (531665871842,531665871856) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw357,pw421,![pw426,pw427,pw428,pw429]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-5/8:ℚ) pw366.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw366 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap61Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw58.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00100110101 : Fin 3 → ℚ := ![(48521/262144:ℚ), (5888093/16777216:ℚ), (-886477/1048576:ℚ)]

private def mixed_00100110101 : ℚ := (-6961/16384:ℚ)

private def form_00100110101 : CornerBilinear := cornerBilinearOf 1 shift_00100110101 mixed_00100110101

private theorem check_00100110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100110101) (cross:=mixed_00100110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100110101) (ps:=profiles) box_00100110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt87 pt84 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw35,pw352,pw59] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private theorem check_0010011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011010 :=
  adaptiveCornerCheck_split box_0010011010 false check_00100110100 check_00100110101

private def box_0010011011 : RayRectangle := box_001001101.half true true

private theorem check_0010011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011011 :=
  adaptiveCornerCheck_omitted (r:=box_0010011011) (main:=1) ![⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001101 :=
  adaptiveCornerCheck_split box_001001101 true check_0010011010 check_0010011011

private theorem check_00100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100110 :=
  adaptiveCornerCheck_split box_00100110 false check_001001100 check_001001101

private def box_00100111 : RayRectangle := box_0010011.half false true

private def pw430 := cornerPower qLo qHi (9003771/33554432:ℚ) (1242998443007,1242998443027) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (32939269/33554432:ℚ) (9710986377083,9710986377088) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (21586683/33554432:ℚ) (4970250514759,4970250514785) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (3579141/33554432:ℚ) (288046286241,288046286251) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw357,pw13,![pw430,pw431,pw432,pw433]⟩

private def pw434 := cornerPower qLo qHi (5480883/16777216:ℚ) (1697912387496,1697912387520) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (15490637/16777216:ℚ) (8812113219177,8812113219188) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (9675187/16777216:ℚ) (4179246884545,4179246884573) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (2907725/16777216:ℚ) (621698095402,621698095417) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw434,pw435,pw436,pw437]⟩

private def shift_00100111 : Fin 3 → ℚ := ![(314095/2097152:ℚ), (1387711/4194304:ℚ), (-1686535/2097152:ℚ)]

private def mixed_00100111 : ℚ := (-87469/262144:ℚ)

private def form_00100111 : CornerBilinear := cornerBilinearOf 1 shift_00100111 mixed_00100111

private theorem check_00100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100111) (cross:=mixed_00100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100111) (ps:=profiles) box_00100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt89 pt85 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw35,pw352,pw93] (by decide +kernel) (gx:=gap58Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_split box_0010011 false check_00100110 check_00100111

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def box_0010100 : RayRectangle := box_001010.half false false

private def pw438 := cornerPower qLo qHi (5917305/16777216:ℚ) (1917133718686,1917133718710) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (19248519/16777216:ℚ) (12433301908298,12433301908319) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (14305913/16777216:ℚ) (7768081148094,7768081148111) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw438,pw439,pw440,pw438]⟩

private def pw441 := cornerPower qLo qHi (13679893/33554432:ℚ) (2412082258371,2412082258397) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (36651755/33554432:ℚ) (11502048698884,11502048698898) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (26262805/33554432:ℚ) (6781817051719,6781817051740) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (9485589/33554432:ℚ) (1350062635188,1350062635210) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw47,pw3,![pw441,pw442,pw443,pw444]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw33.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010100 : Fin 3 → ℚ := ![(551015/2097152:ℚ), (2918521/8388608:ℚ), (-1817023/2097152:ℚ)]

private def mixed_0010100 : ℚ := (-149573/524288:ℚ)

private def form_0010100 : CornerBilinear := cornerBilinearOf 1 shift_0010100 mixed_0010100

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100) (cross:=mixed_0010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100) (ps:=profiles) box_0010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt91 pt69 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw17,pw92,pw67] (by decide +kernel) (gx:=gap44Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_0010101 : RayRectangle := box_001010.half false true

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_omitted (r:=box_0010101) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 false check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half false true

private def box_0010110 : RayRectangle := box_001011.half false false

private theorem check_0010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_omitted (r:=box_0010110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010111 : RayRectangle := box_001011.half false true

private def box_00101110 : RayRectangle := box_0010111.half true false

private theorem check_00101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101110 :=
  adaptiveCornerCheck_omitted (r:=box_00101110) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101111 : RayRectangle := box_0010111.half true true

private theorem check_00101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101111 :=
  adaptiveCornerCheck_omitted (r:=box_00101111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_split box_0010111 true check_00101110 check_00101111

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw445 := cornerPower qLo qHi (25946281/33554432:ℚ) (6652726511912,6652726511934) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (41162583/33554432:ℚ) (13825146607804,13825146607837) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw445,pw446,pw445,pw445]⟩

private def pw447 := cornerPower qLo qHi (15566449/33554432:ℚ) (2960188531871,2960188531899) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (34765199/33554432:ℚ) (10577918710405,10577918710412) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (23955057/33554432:ℚ) (5861874086630,5861874086654) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (7177841/33554432:ℚ) (867884163576,867884163593) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw447,pw448,pw449,pw450]⟩

private def pw451 := cornerPower qLo qHi (29981441/33554432:ℚ) (8365645786028,8365645786041) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (37127423/33554432:ℚ) (11739538961713,11739538961728) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (21592833/33554432:ℚ) (4972495030512,4972495030539) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw451,pw452,pw453,pw453]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw454 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(382893/2097152:ℚ), (5340205/16777216:ℚ), (-6936347/8388608:ℚ)]

private def mixed_00110 : ℚ := (-303321/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt93 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw454,pw15,pw189] (by decide +kernel) (gx:=gap1Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_omitted (r:=box_001110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (2962962962958,2962962963027),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private theorem check_001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_omitted (r:=box_001111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (0,0),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw455 := cornerPower qLo qHi (17222871/33554432:ℚ) (3474758116040,3474758116068) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (24720169/33554432:ℚ) (6161378987780,6161378987803) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (42388695/33554432:ℚ) (14483513854861,14483513854900) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw455,pw455,pw456,pw457]⟩

private def pw458 := cornerPower qLo qHi (8276439/33554432:ℚ) (1087655085265,1087655085284) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (25277993/33554432:ℚ) (6383193920800,6383193920822) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (16665047/33554432:ℚ) (3298080029892,3298080029920) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (16889385/33554432:ℚ) (3368724780957,3368724780984) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw13,pw115,![pw458,pw459,pw460,pw461]⟩

private def gap64Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap64 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw462 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(195849/2097152:ℚ), (4698171/16777216:ℚ), (-1121889/2097152:ℚ)]

private def mixed_0100 : ℚ := (-126509/2097152:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 1 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt25 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw366,pw15,pw92,pw462] (by decide +kernel) (gx:=gap2Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def pw463 := cornerPower qLo qHi (13686269/33554432:ℚ) (2413864374126,2413864374152) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (19868163/33554432:ℚ) (4357876652132,4357876652159) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (47240701/33554432:ℚ) (17197774067277,17197774067342) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw115,pw0,![pw463,pw463,pw464,pw465]⟩

private def pw466 := cornerPower qLo qHi (1544255/4194304:ℚ) (2052201327962,2052201327987) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (2650049/4194304:ℚ) (4830020421367,4830020421394) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw115,pw115,![pw466,pw467,pw466,pw467]⟩

private def pw468 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(116703/4194304:ℚ), (552897/2097152:ℚ), (-9263093/16777216:ℚ)]

private def mixed_0101 : ℚ := (-540999/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt97 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw189,pw32,pw468] (by decide +kernel) (gx:=gap15Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw469 := cornerPower qLo qHi (7522219/16777216:ℚ) (2804402827119,2804402827146) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (13449301/16777216:ℚ) (7043874527791,7043874527811) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (5060693/16777216:ℚ) (1496274661099,1496274661121) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw469,pw470,pw469,pw471]⟩

private def gap65Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap65 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw472 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw473 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(195849/2097152:ℚ), (4698171/16777216:ℚ), (-2853761/4194304:ℚ)]

private def mixed_011000 : ℚ := (-140033/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 1 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt90 pt97 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw472,pw16,pw473,pw140] (by decide +kernel) (gx:=gap2Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw474 := cornerPower qLo qHi (9026663/16777216:ℚ) (3744033424878,3744033424906) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (16139161/16777216:ℚ) (9403962930557,9403962930564) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (638055/16777216:ℚ) (56178782506,56178782511) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw474,pw475,pw474,pw476]⟩

private def pw477 := cornerPower qLo qHi (5546471/8388608:ℚ) (5190686372108,5190686372134) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (7036441/8388608:ℚ) (7568485019927,7568485019944) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (3449319/8388608:ℚ) (2444969004335,2444969004361) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (744985/8388608:ℚ) (215449143924,215449143933) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw477,pw478,pw479,pw480]⟩

private def shift_011001 : Fin 3 → ℚ := ![(80759/2097152:ℚ), (2420719/8388608:ℚ), (-749257/1048576:ℚ)]

private def mixed_011001 : ℚ := (-24943/524288:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 1 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt101 pt100 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw352,pw66,pw37,pw60] (by decide +kernel) (gx:=gap2Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private theorem check_011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_omitted (r:=box_011010) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_011011 : RayRectangle := box_01101.half false true

private theorem check_011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_omitted (r:=box_011011) (main:=1) ![⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw481 := cornerPower qLo qHi (26534897/33554432:ℚ) (6893516715312,6893516715332) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (23796751/33554432:ℚ) (5800594668232,5800594668256) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (9757681/33554432:ℚ) (1411955218462,1411955218483) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (7019535/33554432:ℚ) (837742648281,837742648298) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw115,pw3,![pw481,pw482,pw483,pw484]⟩

private def gap66Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap66 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(116703/4194304:ℚ), (552897/2097152:ℚ), (-5792249/8388608:ℚ)]

private def mixed_01110 : ℚ := (-67853/524288:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt102 pt99 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw128,pw14,pw473] (by decide +kernel) (gx:=gap15Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw485 := cornerPower qLo qHi (9220321/8388608:ℚ) (11616423681666,11616423681681) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (7556895/8388608:ℚ) (8474761371389,8474761371401) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (2928865/8388608:ℚ) (1886631673837,1886631673861) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw485,pw486,pw487,pw487]⟩

private def pw488 := cornerPower qLo qHi (41535927/33554432:ℚ) (14024417758051,14024417758086) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (25572937/33554432:ℚ) (6501642870723,6501642870745) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (7981495/33554432:ℚ) (1026864969567,1026864969585) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw115,pw0,![pw488,pw489,pw490,pw490]⟩

private def shift_01111 : Fin 3 → ℚ := ![(150921/4194304:ℚ), (5243349/16777216:ℚ), (-3306211/4194304:ℚ)]

private def mixed_01111 : ℚ := (-152815/1048576:ℚ)

private def form_01111 : CornerBilinear := cornerBilinearOf 1 shift_01111 mixed_01111

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01111) (cross:=mixed_01111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01111) (ps:=profiles) box_01111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt104 pt103 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw454,pw92,pw34,pw67] (by decide +kernel) (gx:=gap15Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw491 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw491,pw491,pw491,pw492]⟩

private def pw493 := cornerPower qLo qHi (3998419/2097152:ℚ) (27809875480269,27809875480463) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (195885/2097152:ℚ) (233387222962,233387222970) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw493,pw494,pw494,pw494]⟩

private def gap67Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap67 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap68Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap68 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw495 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw496 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_1 : Fin 3 → ℚ := ![(-2596619/33554432:ℚ), (2852387/16777216:ℚ), (-5416941/8388608:ℚ)]

private def mixed_1 : ℚ := (-8726503/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw495,pw189,pw37,pw496] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(117/800:ℚ), (499/1200:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(11583/80000:ℚ), (16467/40000:ℚ), (34683/80000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (1039/2400:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (34287/80000:ℚ), (34683/80000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ)], ![(332220024851843/768000000000000:ℚ), (158746591685707/384000000000000:ℚ), (118286791776743/768000000000000:ℚ)], ![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ)], ![(332951875234291/768000000000000:ℚ), (329642178624199/768000000000000:ℚ), (10540594614151/76800000000000:ℚ)], ![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)], ![(21513889239173/48000000000000:ℚ), (39787303736599/96000000000000:ℚ), (2636983557011/19200000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitZeroBox010111Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(117/800:ℚ), (499/1200:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(11583/80000:ℚ), (16467/40000:ℚ), (34683/80000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (1039/2400:ℚ), (1051/2400:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (34287/80000:ℚ), (34683/80000:ℚ), (1/100:ℚ)], ![(31/240:ℚ), (499/1200:ℚ), (91/200:ℚ), (0:ℚ)], ![(1023/8000:ℚ), (16467/40000:ℚ), (9009/20000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(1051/2400:ℚ), (499/1200:ℚ), (117/800:ℚ)], ![(332220024851843/768000000000000:ℚ), (158746591685707/384000000000000:ℚ), (118286791776743/768000000000000:ℚ)], ![(1051/2400:ℚ), (1039/2400:ℚ), (31/240:ℚ)], ![(332951875234291/768000000000000:ℚ), (329642178624199/768000000000000:ℚ), (10540594614151/76800000000000:ℚ)], ![(91/200:ℚ), (499/1200:ℚ), (31/240:ℚ)], ![(21513889239173/48000000000000:ℚ), (39787303736599/96000000000000:ℚ), (2636983557011/19200000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitZeroBox010111Ray1.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

