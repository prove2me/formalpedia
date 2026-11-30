-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g41
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:23:32.370215+00:00
-- url     : https://prove2.me/submissions/1e8e9f2e-fafe-4bb8-ad0c-43bb93f4189c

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

namespace HlawkaExplicitHighZeroBox1101Ray2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)]⟩,
  ⟨![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(28891003/65536000:ℚ), (609604679/1677721600:ℚ), (1642536221/8388608000:ℚ)]⟩,
  ⟨![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(115563997/262144000:ℚ), (1657181087/4194304000:ℚ), (688098961/4194304000:ℚ)]⟩,
  ⟨![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(3963534373/8388608000:ℚ), (304887571/838860800:ℚ), (1376197917/8388608000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (1294197/4194304:ℚ) (1551042924004,1551042924026) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2900107/4194304:ℚ) (5572066418014,5572066418039) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (5488501/4194304:ℚ) (15314889286171,15314889286217) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (7428633/33554432:ℚ) (916434836110,916434836127) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (9348583/33554432:ℚ) (1319287077073,1319287077094) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (57760281/33554432:ℚ) (23651572080035,23651572080175) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (2465945/4194304:ℚ) (4309097969625,4309097969652) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1728359/4194304:ℚ) (2453286724820,2453286724846) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (368793/4194304:ℚ) (212067529223,212067529231) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (4563097/4194304:ℚ) (11429028208783,11429028208796) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-30793/262144:ℚ), (2558943/16777216:ℚ), (-1540541/2097152:ℚ)]

private def mixed_000 : ℚ := (-959673/4194304:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (15693727/33554432:ℚ) (2998642250019,2998642250046) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (1083489/33554432:ℚ) (43345016570,43345016575) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (49248159/33554432:ℚ) (18370387758099,18370387758177) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (15210415/33554432:ℚ) (2853598660767,2853598660794) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (18344017/33554432:ℚ) (3840032944181,3840032944209) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (48764847/33554432:ℚ) (18085466523349,18085466523424) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (690873/1048576:ℚ) (5161811152958,5161811152984) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (166585/1048576:ℚ) (541591685801,541591685814) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (357703/1048576:ℚ) (1818444060971,1818444060995) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (1215161/1048576:ℚ) (12632559284641,12632559284664) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(835493/2097152:ℚ), (1491087/8388608:ℚ), (-12228241/16777216:ℚ)]

private def mixed_0010 : ℚ := (1367573/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw35 := cornerPower qLo qHi (18529663/33554432:ℚ) (3901809957932,3901809957959) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1752447/33554432:ℚ) (92877743197,92877743203) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (6636161/33554432:ℚ) (766392283903,766392283919) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (43695487/33554432:ℚ) (15197568406326,15197568406372) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (25451321/33554432:ℚ) (6452704747289,6452704747311) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (8103111/33554432:ℚ) (1051774522880,1051774522899) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (285497/33554432:ℚ) (5234708541,5234708545) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (33839929/33554432:ℚ) (10135191321391,10135191321394) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-1529457/4194304:ℚ), (-1420875/8388608:ℚ), (-7198933/8388608:ℚ)]

private def mixed_00110 : ℚ := (-2887825/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def pw49 := cornerPower qLo qHi (31573683/33554432:ℚ) (9080670662644,9080670662653) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (1980749/33554432:ℚ) (112773530393,112773530400) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw49,pw50,pw50,pw49]⟩

private def gap4Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_00111 : Fin 3 → ℚ := ![(-964029/2097152:ℚ), (-1077139/8388608:ℚ), (-14796467/16777216:ℚ)]

private def mixed_00111 : ℚ := (-2544089/2097152:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 2 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt6 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw44,pw52,pw53] (by decide +kernel) (gx:=gap4Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw54 := cornerPower qLo qHi (15768337/33554432:ℚ) (3021268764713,3021268764741) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (34563311/33554432:ℚ) (10480723215709,10480723215715) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (32545553/33554432:ℚ) (9527658725647,9527658725653) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw54,pw55,pw54,pw56]⟩

private def pw57 := cornerPower qLo qHi (25155899/33554432:ℚ) (6334396778377,6334396778399) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (25175749/33554432:ℚ) (6342320790522,6342320790544) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (8378683/33554432:ℚ) (1109028219075,1109028219094) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw57,pw58,pw59,pw57]⟩

private def gap5Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw60 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-30793/262144:ℚ), (2946691/8388608:ℚ), (-1540541/2097152:ℚ)]

private def mixed_0100 : ℚ := (-6789/2097152:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt10 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw61,pw16,pw53] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def pw62 := cornerPower qLo qHi (5412309/8388608:ℚ) (4993097414628,4993097414655) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (11364907/8388608:ℚ) (16181489376758,16181489376813) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw62,pw63,pw62,pw62]⟩

private def pw64 := cornerPower qLo qHi (30438029/33554432:ℚ) (8568468485527,8568468485539) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (36670835/33554432:ℚ) (11511540396723,11511540396737) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (13660813/33554432:ℚ) (2406752229760,2406752229786) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw64,pw65,pw66,pw66]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-1597723/8388608:ℚ), (3705247/8388608:ℚ), (-3270721/4194304:ℚ)]

private def mixed_0101 : ℚ := (598769/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 2 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw69,pw70] (by decide +kernel) (gx:=gap0Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw71 := cornerPower qLo qHi (11110985/16777216:ℚ) (5204074267138,5204074267163) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (9860535/16777216:ℚ) (4306851322359,4306851322387) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (2722377/16777216:ℚ) (560069063133,560069063147) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (15305289/16777216:ℚ) (8645583160495,8645583160507) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (6915909/8388608:ℚ) (7364033326021,7364033326039) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (3569851/8388608:ℚ) (2581759679796,2581759679823) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (624453/8388608:ℚ) (162877437562,162877437569) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw75,pw76,pw77,pw75]⟩

private def gap7Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-1529457/4194304:ℚ), (566021/1048576:ℚ), (-7198933/8388608:ℚ)]

private def mixed_011000 : ℚ := (282095/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt14 pt8 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw17,pw79,pw80] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw81 := cornerPower qLo qHi (30053773/33554432:ℚ) (8397657039103,8397657039116) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (20277875/33554432:ℚ) (4501167700981,4501167701008) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (4887949/33554432:ℚ) (472045171937,472045171950) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (21665165/33554432:ℚ) (4998921509076,4998921509102) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw81,pw82,pw83,pw84]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_011001 : Fin 3 → ℚ := ![(-895577/2097152:ℚ), (2347959/4194304:ℚ), (-14481741/16777216:ℚ)]

private def mixed_011001 : ℚ := (33987/65536:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt11 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw45,pw44,pw67] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw86 := cornerPower qLo qHi (28999059/33554432:ℚ) (7935371955746,7935371955761) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (4555373/33554432:ℚ) (422162246669,422162246681) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (361069/33554432:ℚ) (7595225952,7595225956) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (33193363/33554432:ℚ) (9829984607311,9829984607315) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (30478627/33554432:ℚ) (8586589381450,8586589381462) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (11464413/33554432:ℚ) (1822957529395,1822957529419) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1118499/33554432:ℚ) (45585764100,45585764104) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (26284323/33554432:ℚ) (6790626118565,6790626118585) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw95.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw96 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(-725293/1048576:ℚ), (3447483/4194304:ℚ), (-15769581/16777216:ℚ)]

private def mixed_0110100 : ℚ := (732747/524288:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt15 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw46,pw96,pw61] (by decide +kernel) (gx:=gap9Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw97 := cornerPower qLo qHi (29614249/33554432:ℚ) (8203838515593,8203838515607) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (8134487/33554432:ℚ) (1058236698108,1058236698127) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (254121/33554432:ℚ) (4352664842,4352664845) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw97,pw98,pw99,pw97]⟩

private def pw100 := cornerPower qLo qHi (30404205/33554432:ℚ) (8553381952892,8553381952904) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (3150227/33554432:ℚ) (235286375824,235286375833) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1053075/33554432:ℚ) (41432466602,41432466607) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (32501357/33554432:ℚ) (9507160138283,9507160138289) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw94,pw3,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (31450111/33554432:ℚ) (9024406215601,9024406215610) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (6298625/33554432:ℚ) (705534382822,705534382838) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (7169/33554432:ℚ) (15230910,15230913) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (29352959/33554432:ℚ) (8089409912401,8089409912415) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw94,pw43,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw109 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw109.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw94.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw94 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010100 : Fin 3 → ℚ := ![(-178285/524288:ℚ), (310265/1048576:ℚ), (-15032135/16777216:ℚ)]

private def mixed_011010100 : ℚ := (-107679/32768:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw44,pw109,pw70] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def pw110 := cornerPower qLo qHi (31013325/33554432:ℚ) (8826566709686,8826566709696) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (4638259/33554432:ℚ) (434401500864,434401500876) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (443955/33554432:ℚ) (10538749920,10538749924) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw94,pw94,![pw110,pw111,pw112,pw110]⟩

private def pw113 := cornerPower qLo qHi (32574995/33554432:ℚ) (9541323287716,9541323287722) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (3076589/33554432:ℚ) (226628990643,226628990652) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (979437/33554432:ℚ) (36935309036,36935309041) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (30477843/33554432:ℚ) (8586239309686,8586239309698) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw94,![pw113,pw114,pw115,pw116]⟩

private def gap12Cap : ℚ := 4*(pw108.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw108 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw108.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw108 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_0110101010 : Fin 3 → ℚ := ![(-60451/524288:ℚ), (1477/32768:ℚ), (-14796467/16777216:ℚ)]

private def mixed_0110101010 : ℚ := (-383/64:ℚ)

private def form_0110101010 : CornerBilinear := cornerBilinearOf 2 shift_0110101010 mixed_0110101010

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010) (cross:=mixed_0110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010) (ps:=profiles) box_0110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt9 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw117,pw109,pw51] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def pw118 := cornerPower qLo qHi (16583647/16777216:ℚ) (9817751263996,9817751264000) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (2290721/16777216:ℚ) (425997769260,425997769272) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (193569/16777216:ℚ) (8482549201,8482549204) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (14486495/16777216:ℚ) (7924068466421,7924068466436) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw118,pw119,pw120,pw121]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw109.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def shift_0110101011 : Fin 3 → ℚ := ![(-357581/1048576:ℚ), (456277/1048576:ℚ), (-1900685/2097152:ℚ)]

private def mixed_0110101011 : ℚ := (-155513/65536:ℚ)

private def form_0110101011 : CornerBilinear := cornerBilinearOf 2 shift_0110101011 mixed_0110101011

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101011) (cross:=mixed_0110101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101011) (ps:=profiles) box_0110101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt21 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw47,pw122,pw67] (by decide +kernel) (gx:=gap12Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw123 := cornerPower qLo qHi (1000097/1048576:ℚ) (9277194796388,9277194796396) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (310623/1048576:ℚ) (1453982643704,1453982643725) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (17057/1048576:ℚ) (14621162761,14621162765) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (803489/1048576:ℚ) (6557626406545,6557626406566) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw94,pw15,![pw123,pw124,pw125,pw126]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw95.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010110 : Fin 3 → ℚ := ![(-1098671/1048576:ℚ), (231943/262144:ℚ), (-16267149/16777216:ℚ)]

private def mixed_011010110 : ℚ := (311385/131072:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt18 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw109,pw85] (by decide +kernel) (gx:=gap10Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private def box_0110101110 : RayRectangle := box_011010111.half false false

private def pw127 := cornerPower qLo qHi (16180285/16777216:ℚ) (9441970292598,9441970292605) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (2694083/16777216:ℚ) (550871292602,550871292616) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (72643/16777216:ℚ) (1794319276,1794319279) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (14607421/16777216:ℚ) (8029163305987,8029163306001) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw108,pw43,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (32812231/33554432:ℚ) (9651692261595,9651692261600) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (9130809/33554432:ℚ) (1270909986261,1270909986282) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (306375/33554432:ℚ) (5854292539,5854292542) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (25472199/33554432:ℚ) (6461096323133,6461096323155) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw108,pw15,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw122.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_0110101110 : Fin 3 → ℚ := ![(-487503/524288:ℚ), (1746823/2097152:ℚ), (-4035871/4194304:ℚ)]

private def mixed_0110101110 : ℚ := (25333/16384:ℚ)

private def form_0110101110 : CornerBilinear := cornerBilinearOf 2 shift_0110101110 mixed_0110101110

private theorem check_0110101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101110) (cross:=mixed_0110101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101110) (ps:=profiles) box_0110101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw19,pw122,pw136] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0110101111 : RayRectangle := box_011010111.half false true

private theorem check_0110101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101111 :=
  adaptiveCornerCheck_omitted (r:=box_0110101111) (main:=2) ![⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8451144436577,8451144436606),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_split box_011010111 false check_0110101110 check_0110101111

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def pw137 := cornerPower qLo qHi (16329511/16777216:ℚ) (9580361463751,9580361463756) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (8836313/16777216:ℚ) (3619670896377,3619670896405) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1649447/16777216:ℚ) (253126754105,253126754114) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (10038055/16777216:ℚ) (4430389405069,4430389405096) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw43,pw7,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_0110110 : Fin 3 → ℚ := ![(-927581/2097152:ℚ), (2223651/4194304:ℚ), (-14545749/16777216:ℚ)]

private def mixed_0110110 : ℚ := (104871/262144:ℚ)

private def form_0110110 : CornerBilinear := cornerBilinearOf 2 shift_0110110 mixed_0110110

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110110) (cross:=mixed_0110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110110) (ps:=profiles) box_0110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt18 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw141,pw117,pw78] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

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

private def pw142 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (6946685/8388608:ℚ) (7416040371410,7416040371428) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (7733379/8388608:ℚ) (8790592834750,8790592834761) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (2752381/8388608:ℚ) (1709651968555,1709651968578) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (4849533/8388608:ℚ) (4195607026508,4195607026536) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw7,pw142,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (16281009/16777216:ℚ) (9535299537686,9535299537692) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (13079119/16777216:ℚ) (6739069398581,6739069398601) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (3698097/16777216:ℚ) (910100169443,910100169461) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (7892401/16777216:ℚ) (3026270454930,3026270454957) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw15,pw142,![pw147,pw148,pw149,pw150]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011100 : Fin 3 → ℚ := ![(-474381/2097152:ℚ), (1808655/4194304:ℚ), (-13403133/16777216:ℚ)]

private def mixed_011100 : ℚ := (30649/262144:ℚ)

private def form_011100 : CornerBilinear := cornerBilinearOf 2 shift_011100 mixed_011100

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100) (cross:=mixed_011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100) (ps:=profiles) box_011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt29 pt16 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw67,pw52,pw60] (by decide +kernel) (gx:=gap3Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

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

private def pw151 := cornerPower qLo qHi (19127757/33554432:ℚ) (4103298273848,4103298273875) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (22815283/33554432:ℚ) (5426011278233,5426011278258) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (44293581/33554432:ℚ) (15528591190858,15528591190907) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw151,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (25880473/33554432:ℚ) (6626002612193,6626002612215) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (9103257/33554432:ℚ) (1264837115528,1264837115548) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (16062567/33554432:ℚ) (3111108220482,3111108220509) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (34269081/33554432:ℚ) (10339665155307,10339665155312) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw154,pw155,pw156,pw157]⟩

private def shift_10000 : Fin 3 → ℚ := ![(141643/1048576:ℚ), (1491087/8388608:ℚ), (-12228241/16777216:ℚ)]

private def mixed_10000 : ℚ := (144805/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw17,pw31,pw48] (by decide +kernel) (gx:=gap7Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw158 := cornerPower qLo qHi (5764357/8388608:ℚ) (5517568668670,5517568668695) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (6818555/8388608:ℚ) (7200410465161,7200410465179) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (9958661/8388608:ℚ) (13124936714267,13124936714294) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw158,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (30146639/33554432:ℚ) (8438821934778,8438821934790) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (13369423/33554432:ℚ) (2325894334645,2325894334671) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (20185009/33554432:ℚ) (4468539284265,4468539284292) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw161,pw162,pw163,pw161]⟩

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-408357/4194304:ℚ), (1972387/8388608:ℚ), (-175833/262144:ℚ)]

private def mixed_10001 : ℚ := (-336495/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw31,pw78,pw164] (by decide +kernel) (gx:=gap8Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw165 := cornerPower qLo qHi (13158079/16777216:ℚ) (6803666511093,6803666511114) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (575167/16777216:ℚ) (47659263437,47659263442) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3619137/16777216:ℚ) (879494050161,879494050178) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (17352383/16777216:ℚ) (10548789565551,10548789565558) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (30010017/33554432:ℚ) (8378286989852,8378286989865) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (4844193/33554432:ℚ) (465365217414,465365217427) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (11933023/33554432:ℚ) (1942463049182,1942463049206) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw169,pw170,pw171,pw169]⟩

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw173 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(579123/4194304:ℚ), (-6959/2097152:ℚ), (-3436791/4194304:ℚ)]

private def mixed_100100 : ℚ := (39339/524288:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt35 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw172,pw16,pw173] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw174 := cornerPower qLo qHi (14640503/16777216:ℚ) (8058003287821,8058003287835) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (39561/16777216:ℚ) (684835240,684835243) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (2136713/16777216:ℚ) (381505005659,381505005670) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (16737655/16777216:ℚ) (9962652061702,9962652061705) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (27940799/33554432:ℚ) (7481314893887,7481314893905) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (2774975/33554432:ℚ) (192438803558,192438803566) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (9807937/33554432:ℚ) (1423498638006,1423498638028) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (32135103/33554432:ℚ) (9337915599442,9337915599449) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (30465679/33554432:ℚ) (8580808514026,8580808514038) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (1105551/33554432:ℚ) (44752198073,44752198078) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (7283057/33554432:ℚ) (888134066610,888134066627) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw182,pw183,pw184,pw182]⟩

private def pw185 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(1352447/2097152:ℚ), (-54231/131072:ℚ), (-7734319/8388608:ℚ)]

private def mixed_10010100 : ℚ := (13749/8192:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw96,pw19,pw185] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def pw186 := cornerPower qLo qHi (14810515/16777216:ℚ) (8206816059668,8206816059682) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (130451/16777216:ℚ) (4538185146,4538185150) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (3015277/16777216:ℚ) (658537563347,658537563362) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (15859091/16777216:ℚ) (9146627084486,9146627084495) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw94,pw43,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (32772519/33554432:ℚ) (9633184467004,9633184467010) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (781913/33554432:ℚ) (25846620144,25846620148) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (2879065/33554432:ℚ) (204004616152,204004616160) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (30675367/33554432:ℚ) (8674604116857,8674604116868) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw94,pw3,![pw190,pw191,pw192,pw193]⟩

private def gap18Cap : ℚ := 4*(pw94.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw94 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010 : Fin 3 → ℚ := ![(-37565/262144:ℚ), (-195525/2097152:ℚ), (-14796467/16777216:ℚ)]

private def mixed_100101010 : ℚ := (-214703/32768:ℚ)

private def form_100101010 : CornerBilinear := cornerBilinearOf 2 shift_100101010 mixed_100101010

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010) (cross:=mixed_100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010) (ps:=profiles) box_100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt9 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw109,pw79,pw70] (by decide +kernel) (gx:=gap13Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw194 := cornerPower qLo qHi (15658241/16777216:ℚ) (8963708017451,8963708017460) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (70399/16777216:ℚ) (1707265220,1707265223) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (2167551/16777216:ℚ) (390268655401,390268655413) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw94,pw94,![pw194,pw195,pw196,pw194]⟩

private def pw197 := cornerPower qLo qHi (31776779/33554432:ℚ) (9173423802240,9173423802249) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (319499/33554432:ℚ) (6256715115,6256715118) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (5971957/33554432:ℚ) (648424562447,648424562462) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (29679627/33554432:ℚ) (8232562669729,8232562669743) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw43,pw94,![pw197,pw198,pw199,pw200]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(972631/1048576:ℚ), (-257807/262144:ℚ), (-16158773/16777216:ℚ)]

private def mixed_1001010110 : ℚ := (12011/2048:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt39 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw109,pw47,pw51] (by decide +kernel) (gx:=gap14Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def pw201 := cornerPower qLo qHi (32009957/33554432:ℚ) (9280343642921,9280343642929) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (495899/33554432:ℚ) (12558950027,12558950031) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (3641627/33554432:ℚ) (296057380932,296057380942) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (30961381/33554432:ℚ) (8803146811238,8803146811249) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw94,pw108,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (32553717/33554432:ℚ) (9531447060732,9531447060738) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (47861/33554432:ℚ) (308719624,308719627) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (5195019/33554432:ℚ) (519903115157,519903115171) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (29407989/33554432:ℚ) (8113460266278,8113460266293) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw43,pw108,![pw205,pw206,pw207,pw208]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(421353/1048576:ℚ), (-21431/131072:ℚ), (-15298993/16777216:ℚ)]

private def mixed_10010101110 : ℚ := (-83463/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt43 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw122,pw79,pw67] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half false false

private def pw209 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (8109559/8388608:ℚ) (9477912193846,9477912193852) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (16905/8388608:ℚ) (533895973,533895976) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (1065481/8388608:ℚ) (379878804521,379878804532) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (7585271/8388608:ℚ) (8525254318234,8525254318246) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw209,pw108,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (33167055/33554432:ℚ) (9817639134992,9817639134997) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (387377/33554432:ℚ) (8490850688,8490850691) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (3533105/33554432:ℚ) (282196227532,282196227542) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (30021327/33554432:ℚ) (8383292155488,8383292155501) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw209,pw3,![pw214,pw215,pw216,pw217]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw109.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := 4*(pw135.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw135 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011110 : Fin 3 → ℚ := ![(16219/65536:ℚ), (-9555/16384:ℚ), (-15206231/16777216:ℚ)]

private def mixed_100101011110 : ℚ := (33743/16384:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 2 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt41 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw122,pw117,pw67] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half false true

private def pw218 := cornerPower qLo qHi (33457657/33554432:ℚ) (9954326359485,9954326359488) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (96775/33554432:ℚ) (942358840,942358843) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (4291079/33554432:ℚ) (384005844270,384005844282) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (29263353/33554432:ℚ) (8050304854255,8050304854270) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw218,pw219,pw220,pw221]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw96.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011111 : Fin 3 → ℚ := ![(116843/262144:ℚ), (5013/8192:ℚ), (-15518033/16777216:ℚ)]

private def mixed_100101011111 : ℚ := (-175121/16384:ℚ)

private def form_100101011111 : CornerBilinear := cornerBilinearOf 2 shift_100101011111 mixed_100101011111

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011111) (cross:=mixed_100101011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011111) (ps:=profiles) box_100101011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw122,pw117,pw85] (by decide +kernel) (gx:=gap21Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 false check_100101011110 check_100101011111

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

private def pw222 := cornerPower qLo qHi (32072535/33554432:ℚ) (9309115495332,9309115495339) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (2712407/33554432:ℚ) (185607206073,185607206081) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (9870505/33554432:ℚ) (1437918446953,1437918446975) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (27878231/33554432:ℚ) (7454779486877,7454779486895) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(476329/1048576:ℚ), (-445045/1048576:ℚ), (-15068849/16777216:ℚ)]

private def mixed_10010110 : ℚ := (231181/131072:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 2 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt36 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw117,pw226,pw51] (by decide +kernel) (gx:=gap15Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def pw227 := cornerPower qLo qHi (4148867/4194304:ℚ) (9828845456923,9828845456927) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (216707/4194304:ℚ) (91304233444,91304233450) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1094013/4194304:ℚ) (1188383387770,1188383387790) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (3362435/4194304:ℚ) (7044238945569,7044238945589) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw15,pw94,![pw227,pw228,pw229,pw230]⟩

private def shift_100101110 : Fin 3 → ℚ := ![(437847/1048576:ℚ), (-455223/1048576:ℚ), (-15089205/16777216:ℚ)]

private def mixed_100101110 : ℚ := (192699/131072:ℚ)

private def form_100101110 : CornerBilinear := cornerBilinearOf 2 shift_100101110 mixed_100101110

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110) (cross:=mixed_100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110) (ps:=profiles) box_100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt43 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw96,pw19,pw67] (by decide +kernel) (gx:=gap15Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_100101111 : RayRectangle := box_10010111.half true true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def box_10010111100 : RayRectangle := box_1001011110.half false false

private def pw231 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (32432571/33554432:ℚ) (9475288868392,9475288868398) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (975291/33554432:ℚ) (36687809051,36687809055) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (7413317/33554432:ℚ) (913441916914,913441916931) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (28238267/33554432:ℚ) (7607947811438,7607947811455) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw231,pw94,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (33079725/33554432:ℚ) (9776699129301,9776699129306) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (573869/33554432:ℚ) (15829635449,15829635452) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (6766163/33554432:ℚ) (790324220664,790324220680) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (27836845/33554432:ℚ) (7437246601836,7437246601854) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw231,pw108,![pw236,pw237,pw238,pw239]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw95.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111100 : Fin 3 → ℚ := ![(10193/16384:ℚ), (-256109/262144:ℚ), (-15760991/16777216:ℚ)]

private def mixed_10010111100 : ℚ := (16223/4096:ℚ)

private def form_10010111100 : CornerBilinear := cornerBilinearOf 2 shift_10010111100 mixed_10010111100

private theorem check_10010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111100) (cross:=mixed_10010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111100) (ps:=profiles) box_10010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw122,pw44,pw85] (by decide +kernel) (gx:=gap22Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_10010111101 : RayRectangle := box_1001011110.half false true

private theorem check_10010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111101 :=
  adaptiveCornerCheck_omitted (r:=box_10010111101) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8655380965571,8655380965596),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_split box_1001011110 false check_10010111100 check_10010111101

private def box_1001011111 : RayRectangle := box_100101111.half true true

private theorem check_1001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_omitted (r:=box_1001011111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8451144436577,8451144436606),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 true check_1001011110 check_1001011111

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

private def pw240 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (28211977/33554432:ℚ) (7596724506274,7596724506291) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (11434761/33554432:ℚ) (1815490137716,1815490137740) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (17925367/33554432:ℚ) (3702060408361,3702060408389) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (32406281/33554432:ℚ) (9463118109193,9463118109200) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw240,pw7,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (31847079/33554432:ℚ) (9205610523427,9205610523435) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (6681255/33554432:ℚ) (774662815841,774662815857) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (14290265/33554432:ℚ) (2584872765892,2584872765918) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (27652775/33554432:ℚ) (7359451428062,7359451428080) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw240,pw15,![pw245,pw246,pw247,pw248]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001100 : Fin 3 → ℚ := ![(188633/524288:ℚ), (-231031/1048576:ℚ), (-14677105/16777216:ℚ)]

private def mixed_1001100 : ℚ := (247221/262144:ℚ)

private def form_1001100 : CornerBilinear := cornerBilinearOf 2 shift_1001100 mixed_1001100

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100) (cross:=mixed_1001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100) (ps:=profiles) box_1001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt36 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw33,pw61] (by decide +kernel) (gx:=gap23Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw249 := cornerPower qLo qHi (7497323/8388608:ℚ) (8369118141660,8369118141673) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2254443/8388608:ℚ) (1246063380532,1246063380552) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (4037013/8388608:ℚ) (3137391773241,3137391773269) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw240,pw240,![pw249,pw250,pw251,pw249]⟩

private def pw252 := cornerPower qLo qHi (31898257/33554432:ℚ) (9229068433901,9229068433909) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (10926737/33554432:ℚ) (1689320764707,1689320764731) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (18433391/33554432:ℚ) (3869728311815,3869728311843) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (27703953/33554432:ℚ) (7381050942450,7381050942468) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw7,pw240,![pw252,pw253,pw254,pw255]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw226.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw226 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw226.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw226 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw256 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_10011010 : Fin 3 → ℚ := ![(132639/1048576:ℚ), (121373/1048576:ℚ), (-13048399/16777216:ℚ)]

private def mixed_10011010 : ℚ := (25697/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt55 pt34 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw256,pw141,pw51] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def pw257 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (30942061/33554432:ℚ) (8794441897781,8794441897792) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (9970541/33554432:ℚ) (1461084596318,1461084596340) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (17292435/33554432:ℚ) (3497028875662,3497028875690) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (28844909/33554432:ℚ) (7868619128454,7868619128470) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw257,pw240,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (16389293/16777216:ℚ) (9636011146399,9636011146404) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (3806381/16777216:ℚ) (952697552256,952697552274) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (7727955/16777216:ℚ) (2926940915894,2926940915921) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (13243565/16777216:ℚ) (6873858612322,6873858612342) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw257,pw15,![pw262,pw263,pw264,pw265]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw226.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw226 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw266 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_100110110 : Fin 3 → ℚ := ![(159593/1048576:ℚ), (111793/2097152:ℚ), (-13451539/16777216:ℚ)]

private def mixed_100110110 : ℚ := (10631/65536:ℚ)

private def form_100110110 : CornerBilinear := cornerBilinearOf 2 shift_100110110 mixed_100110110

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110110) (cross:=mixed_100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110110) (ps:=profiles) box_100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt54 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw19,pw266,pw85] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_100110111 : RayRectangle := box_10011011.half false true

private def box_1001101110 : RayRectangle := box_100110111.half true false

private def pw267 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (31850113/33554432:ℚ) (9207000570989,9207000570997) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (8781441/33554432:ℚ) (1194703199922,1194703199942) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (16384383/33554432:ℚ) (3210478685961,3210478685988) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (27655809/33554432:ℚ) (7360731266731,7360731266749) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw257,pw267,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (32798129/33554432:ℚ) (9645118517264,9645118517269) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (9729457/33554432:ℚ) (1405487603660,1405487603682) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (17533519/33554432:ℚ) (3574616840956,3574616840984) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (26506673/33554432:ℚ) (6881898863514,6881898863534) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw7,pw267,![pw272,pw273,pw274,pw275]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw46.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw19.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101110 : Fin 3 → ℚ := ![(35365/262144:ℚ), (1301/16384:ℚ), (-13263345/16777216:ℚ)]

private def mixed_1001101110 : ℚ := (2045/16384:ℚ)

private def form_1001101110 : CornerBilinear := cornerBilinearOf 2 shift_1001101110 mixed_1001101110

private theorem check_1001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101110) (cross:=mixed_1001101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101110) (ps:=profiles) box_1001101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt56 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw52,pw33,pw136] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1001101111 : RayRectangle := box_100110111.half true true

private theorem check_1001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101111 :=
  adaptiveCornerCheck_omitted (r:=box_1001101111) (main:=2) ![⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_split box_100110111 true check_1001101110 check_1001101111

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 false check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def pw276 := cornerPower qLo qHi (31017913/33554432:ℚ) (8828636396672,8828636396682) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (3754937/33554432:ℚ) (310790186501,310790186512) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (10925127/33554432:ℚ) (1688926264005,1688926264028) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (28920761/33554432:ℚ) (7901439927893,7901439927908) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw231,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower qLo qHi (16407005/16777216:ℚ) (9652521672101,9652521672106) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (2775517/16777216:ℚ) (577495140867,577495140881) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (6661667/16777216:ℚ) (2313198674995,2313198675021) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (13261277/16777216:ℚ) (6888435073458,6888435073478) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw240,pw231,![pw280,pw281,pw282,pw283]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw79.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111000 : Fin 3 → ℚ := ![(211975/1048576:ℚ), (-20625/524288:ℚ), (-13917981/16777216:ℚ)]

private def mixed_100111000 : ℚ := (40965/131072:ℚ)

private def form_100111000 : CornerBilinear := cornerBilinearOf 2 shift_100111000 mixed_100111000

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111000) (cross:=mixed_100111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111000) (ps:=profiles) box_100111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt61 pt54 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw47,pw46,pw85] (by decide +kernel) (gx:=gap23Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_100111001 : RayRectangle := box_10011100.half true true

private def box_1001110010 : RayRectangle := box_100111001.half false false

private def pw284 := cornerPower qLo qHi (15954339/16777216:ℚ) (9233847695412,9233847695420) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (2322851/16777216:ℚ) (435506869333,435506869345) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (6065757/16777216:ℚ) (1993922486818,1993922486842) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (13857187/16777216:ℚ) (7385451955169,7385451955187) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw267,pw231,![pw284,pw285,pw286,pw287]⟩

private def pw288 := cornerPower qLo qHi (16465895/16777216:ℚ) (9707491892976,9707491892980) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (1785831/16777216:ℚ) (287092874686,287092874696) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (5554201/16777216:ℚ) (1734052300718,1734052300741) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (13320167/16777216:ℚ) (6936981708674,6936981708695) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw267,pw43,![pw288,pw289,pw290,pw291]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw44.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw95.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110010 : Fin 3 → ℚ := ![(252341/1048576:ℚ), (-66043/524288:ℚ), (-14219623/16777216:ℚ)]

private def mixed_1001110010 : ℚ := (15755/32768:ℚ)

private def form_1001110010 : CornerBilinear := cornerBilinearOf 2 shift_1001110010 mixed_1001110010

private theorem check_1001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110010) (cross:=mixed_1001110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110010) (ps:=profiles) box_1001110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt49 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw117,pw226,pw136] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1001110011 : RayRectangle := box_100111001.half false true

private theorem check_1001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110011 :=
  adaptiveCornerCheck_omitted (r:=box_1001110011) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_split box_100111001 false check_1001110010 check_1001110011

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

private def pw292 := cornerPower qLo qHi (13385867/16777216:ℚ) (6991290593796,6991290593816) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (9191563/16777216:ℚ) (3853016894789,3853016894817) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (11779957/16777216:ℚ) (5709360901753,5709360901777) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (17580171/16777216:ℚ) (10769109907060,10769109907069) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw7,pw142,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (27561815/33554432:ℚ) (7321119739562,7321119739580) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (31158441/33554432:ℚ) (8892116504672,8892116504682) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (35950423/33554432:ℚ) (11155168791434,11155168791445) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw142,pw0,![pw296,pw296,pw297,pw298]⟩

private def pw299 := cornerPower qLo qHi (15363769/16777216:ℚ) (8697999166915,8697999166926) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (11169465/16777216:ℚ) (5247553796622,5247553796648) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (13996359/16777216:ℚ) (7503360413065,7503360413083) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw142,pw142,![pw299,pw300,pw301,pw299]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw60.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101000 : Fin 3 → ℚ := ![(1884249/4194304:ℚ), (-38573/262144:ℚ), (-8258663/8388608:ℚ)]

private def mixed_101000 : ℚ := (548583/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw78,pw67,pw173] (by decide +kernel) (gx:=gap17Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw302 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (28763901/33554432:ℚ) (7833623061718,7833623061734) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (20375293/33554432:ℚ) (4535489524839,4535489524867) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (25762051/33554432:ℚ) (6578012828164,6578012828185) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (32958205/33554432:ℚ) (9719836099220,9719836099225) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw302,pw142,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower qLo qHi (8021867/8388608:ℚ) (9315986184819,9315986184826) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (3827563/8388608:ℚ) (2883342329392,2883342329419) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (5609621/8388608:ℚ) (5284667782886,5284667782912) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (6973291/8388608:ℚ) (7461109486373,7461109486390) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw302,pw7,![pw307,pw308,pw309,pw310]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010 : Fin 3 → ℚ := ![(258999/2097152:ℚ), (614047/4194304:ℚ), (-12766621/16777216:ℚ)]

private def mixed_1010010 : ℚ := (25669/262144:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt34 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw141,pw45,pw185] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def pw311 := cornerPower qLo qHi (30404497/33554432:ℚ) (8553512151781,8553512151793) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (17821585/33554432:ℚ) (3668146344300,3668146344328) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (24121455/33554432:ℚ) (5926541719750,5926541719774) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw302,pw302,![pw311,pw312,pw313,pw311]⟩

private def pw314 := cornerPower qLo qHi (32361049/33554432:ℚ) (9442191807451,9442191807458) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (19778137/33554432:ℚ) (4326621050805,4326621050832) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (26359207/33554432:ℚ) (6821315112083,6821315112104) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (28166745/33554432:ℚ) (7577429101618,7577429101635) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw142,pw302,![pw314,pw315,pw316,pw317]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw141.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw141.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110 : Fin 3 → ℚ := ![(176025/2097152:ℚ), (421131/2097152:ℚ), (-6112313/8388608:ℚ)]

private def mixed_10100110 : ℚ := (7085/262144:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt70 pt67 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw31,pw78,pw70] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def pw318 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (31382525/33554432:ℚ) (8993687783114,8993687783123) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (18799613/33554432:ℚ) (3992288131990,3992288132018) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (25240579/33554432:ℚ) (6368226033777,6368226033800) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (29285373/33554432:ℚ) (8059908145678,8059908145693) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw318,pw302,![pw319,pw320,pw321,pw322]⟩

private def pw323 := cornerPower qLo qHi (8264921/8388608:ℚ) (9767312886796,9767312886801) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (4070617/8388608:ℚ) (3178884637312,3178884637340) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (5890855/8388608:ℚ) (5710707579243,5710707579267) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (6692057/8388608:ℚ) (6989839501219,6989839501239) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw318,pw7,![pw323,pw324,pw325,pw326]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw141.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001110 : Fin 3 → ℚ := ![(12451/131072:ℚ), (356061/2097152:ℚ), (-1569057/2097152:ℚ)]

private def mixed_101001110 : ℚ := (1453/32768:ℚ)

private def form_101001110 : CornerBilinear := cornerBilinearOf 2 shift_101001110 mixed_101001110

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110) (cross:=mixed_101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110) (ps:=profiles) box_101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt69 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw33,pw45,pw85] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_101001111 : RayRectangle := box_10100111.half false true

private def box_1010011110 : RayRectangle := box_101001111.half true false

private def pw327 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (32215775/33554432:ℚ) (9375097425480,9375097425487) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (17535711/33554432:ℚ) (3575325171272,3575325171300) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (24407329/33554432:ℚ) (6038251667336,6038251667359) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (28021471/33554432:ℚ) (7515579628709,7515579628727) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw318,pw327,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (16595957/16777216:ℚ) (9829304490650,9829304490654) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (9255925/16777216:ℚ) (3895866591490,3895866591518) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (12764171/16777216:ℚ) (6483682055530,6483682055552) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (13450229/16777216:ℚ) (7044644876981,7044644877001) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw142,pw327,![pw332,pw333,pw334,pw335]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw31.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw33.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw336 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_1010011110 : Fin 3 → ℚ := ![(46951/524288:ℚ), (189091/1048576:ℚ), (-12436395/16777216:ℚ)]

private def mixed_1010011110 : ℚ := (2385/65536:ℚ)

private def form_1010011110 : CornerBilinear := cornerBilinearOf 2 shift_1010011110 mixed_1010011110

private theorem check_1010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011110) (cross:=mixed_1010011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011110) (ps:=profiles) box_1010011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt71 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw17,pw336,pw136] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_1010011111 : RayRectangle := box_101001111.half true true

private theorem check_1010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011111 :=
  adaptiveCornerCheck_omitted (r:=box_1010011111) (main:=2) ![⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_split box_101001111 true check_1010011110 check_1010011111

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

private def pw337 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (7382629/8388608:ℚ) (8167104146853,8167104146867) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (8346011/8388608:ℚ) (9919635887372,9919635887375) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (8431205/8388608:ℚ) (10080603183017,10080603183020) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw337,pw0,![pw338,pw338,pw339,pw340]⟩

private def pw341 := cornerPower qLo qHi (16345943/16777216:ℚ) (9595645776544,9595645776550) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (12151639/16777216:ℚ) (5997502941430,5997502941454) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (15111337/16777216:ℚ) (8472581403897,8472581403909) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (14248791/16777216:ℚ) (7718977607959,7718977607976) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw337,pw142,![pw341,pw342,pw343,pw344]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw60.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100 : Fin 3 → ℚ := ![(145863/2097152:ℚ), (1002463/4194304:ℚ), (-11739757/16777216:ℚ)]

private def mixed_1010100 : ℚ := (4353/524288:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw85,pw70,pw80] (by decide +kernel) (gx:=gap42Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def pw345 := cornerPower qLo qHi (31096395/33554432:ℚ) (8864068038345,8864068038355) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (26902091/33554432:ℚ) (7045322693764,7045322693784) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (31818165/33554432:ℚ) (9192367266478,9192367266486) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw337,pw337,![pw345,pw346,pw347,pw345]⟩

private def pw348 := cornerPower qLo qHi (31499217/33554432:ℚ) (9046749563573,9046749563582) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (35609647/33554432:ℚ) (10988039406443,10988039406453) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw348,pw348,pw349,pw348]⟩

private def pw350 := cornerPower qLo qHi (16532097/16777216:ℚ) (9769424864180,9769424864185) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (14434945/16777216:ℚ) (7879422719657,7879422719673) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (17022335/16777216:ℚ) (10232554226596,10232554226600) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw337,![pw350,pw351,pw352,pw351]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw136.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw136.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010 : Fin 3 → ℚ := ![(135667/2097152:ℚ), (524959/2097152:ℚ), (-11549937/16777216:ℚ)]

private def mixed_10101010 : ℚ := (451/131072:ℚ)

private def form_10101010 : CornerBilinear := cornerBilinearOf 2 shift_10101010 mixed_10101010

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010) (cross:=mixed_10101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010) (ps:=profiles) box_10101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw51,pw185,pw61] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def pw353 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (249143/262144:ℚ) (9225421656831,9225421656839) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (199991/262144:ℚ) (6512087050352,6512087050374) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (242377/262144:ℚ) (8831498074471,8831498074482) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (232759/262144:ℚ) (8282528423750,8282528423763) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw337,pw353,![pw354,pw355,pw356,pw357]⟩

private def pw358 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (4010035/4194304:ℚ) (9312678744695,9312678744703) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (3485747/4194304:ℚ) (7458062293410,7458062293427) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (4116429/4194304:ℚ) (9707324632882,9707324632886) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (3747891/4194304:ℚ) (8366391870826,8366391870839) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw358,pw337,![pw359,pw360,pw361,pw362]⟩

private def pw363 := cornerPower qLo qHi (32873581/33554432:ℚ) (9680310219258,9680310219263) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (26582125/33554432:ℚ) (6912973359628,6912973359648) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (32138131/33554432:ℚ) (9339310223264,9339310223271) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (28679277/33554432:ℚ) (7797126377607,7797126377623) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw358,pw353,![pw363,pw364,pw365,pw366]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw136.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw336.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw336 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100 : Fin 3 → ℚ := ![(73203/1048576:ℚ), (246155/1048576:ℚ), (-11778683/16777216:ℚ)]

private def mixed_1010101100 : ℚ := (19/2048:ℚ)

private def form_1010101100 : CornerBilinear := cornerBilinearOf 2 shift_1010101100 mixed_1010101100

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100) (cross:=mixed_1010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100) (ps:=profiles) box_1010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw78,pw70,pw67] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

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

private def box_1010110 : RayRectangle := box_101011.half false false

private def box_10101100 : RayRectangle := box_1010110.half true false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def pw367 := cornerPower qLo qHi (31709633/33554432:ℚ) (9142720000422,9142720000430) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (23321025/33554432:ℚ) (5617878566894,5617878566918) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (29107775/33554432:ℚ) (7982575165897,7982575165912) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (29612481/33554432:ℚ) (8203062250516,8203062250530) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw353,pw142,![pw367,pw368,pw369,pw370]⟩

private def pw371 := cornerPower qLo qHi (33340013/33554432:ℚ) (9898907442017,9898907442021) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (20757101/33554432:ℚ) (4670931095133,4670931095160) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (27477395/33554432:ℚ) (7285610233323,7285610233342) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (27048557/33554432:ℚ) (7106214823076,7106214823096) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw353,pw302,![pw371,pw372,pw373,pw374]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw60.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000 : Fin 3 → ℚ := ![(85267/1048576:ℚ), (426069/2097152:ℚ), (-190495/262144:ℚ)]

private def mixed_101011000 : ℚ := (3131/131072:ℚ)

private def form_101011000 : CornerBilinear := cornerBilinearOf 2 shift_101011000 mixed_101011000

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000) (cross:=mixed_101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000) (ps:=profiles) box_101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt71 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw18,pw136,pw67] (by decide +kernel) (gx:=gap47Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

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

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101101) (main:=2) ![⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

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

private def pw375 := cornerPower qLo qHi (31116395/33554432:ℚ) (8873105650611,8873105650621) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (14339179/33554432:ℚ) (2598910125374,2598910125401) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (21312405/33554432:ℚ) (4870530456481,4870530456508) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (29019243/33554432:ℚ) (7944127799541,7944127799557) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw327,pw7,![pw375,pw376,pw377,pw378]⟩

private def pw379 := cornerPower qLo qHi (32857331/33554432:ℚ) (9672727031346,9672727031351) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (11885811/33554432:ℚ) (1930296412040,1930296412064) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (19571469/33554432:ℚ) (4255183848373,4255183848400) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (26565875/33554432:ℚ) (6906276520292,6906276520313) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw327,pw240,![pw379,pw380,pw381,pw382]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100000 : Fin 3 → ℚ := ![(30387/262144:ℚ), (130039/1048576:ℚ), (-12959671/16777216:ℚ)]

private def mixed_101100000 : ℚ := (5341/65536:ℚ)

private def form_101100000 : CornerBilinear := cornerBilinearOf 2 shift_101100000 mixed_101100000

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000) (cross:=mixed_101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000) (ps:=profiles) box_101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt56 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw46,pw69,pw85] (by decide +kernel) (gx:=gap48Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_101100001 : RayRectangle := box_10110000.half false true

private def box_1011000010 : RayRectangle := box_101100001.half true false

private def pw383 := cornerPower qLo qHi (31979891/33554432:ℚ) (9266531716022,9266531716029) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (13105523/33554432:ℚ) (2253548391759,2253548391784) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (20448909/33554432:ℚ) (4561489322988,4561489323015) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (27785587/33554432:ℚ) (7415552643604,7415552643622) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw327,pw257,![pw383,pw384,pw385,pw386]⟩

private def pw387 := cornerPower qLo qHi (32946649/33554432:ℚ) (9714435059469,9714435059474) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (14072281/33554432:ℚ) (2522657577399,2522657577426) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (21579303/33554432:ℚ) (4967557589575,4967557589601) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (26655193/33554432:ℚ) (6943115235876,6943115235896) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw302,pw257,![pw387,pw388,pw389,pw390]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw33.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw46.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000010 : Fin 3 → ℚ := ![(112023/1048576:ℚ), (146245/1048576:ℚ), (-6409085/8388608:ℚ)]

private def mixed_1011000010 : ℚ := (4315/65536:ℚ)

private def form_1011000010 : CornerBilinear := cornerBilinearOf 2 shift_1011000010 mixed_1011000010

private theorem check_1011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000010) (cross:=mixed_1011000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000010) (ps:=profiles) box_1011000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt88 pt69 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw32,pw31,pw136] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_1011000011 : RayRectangle := box_101100001.half true true

private theorem check_1011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000011 :=
  adaptiveCornerCheck_omitted (r:=box_1011000011) (main:=2) ![⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_split box_101100001 true check_1011000010 check_1011000011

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

private def pw391 := cornerPower qLo qHi (32011263/33554432:ℚ) (9280943774276,9280943774284) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (2591745/33554432:ℚ) (172691862669,172691862676) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (1543169/33554432:ℚ) (75922754007,75922754012) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (30962687/33554432:ℚ) (8803735363655,8803735363665) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw3,pw108,![pw391,pw392,pw393,pw394]⟩

private def pw395 := cornerPower qLo qHi (2007149/2097152:ℚ) (9328374990012,9328374990019) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (90003/2097152:ℚ) (68040138992,68040138997) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (155539/2097152:ℚ) (161928858739,161928858746) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (1941613/2097152:ℚ) (8850252941487,8850252941498) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw108,pw3,![pw395,pw396,pw397,pw398]⟩

private def pw399 := cornerPower qLo qHi (16378037/16777216:ℚ) (9625524107110,9625524107115) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (923467/16777216:ℚ) (100939018146,100939018152) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (15329461/16777216:ℚ) (8667234504256,8667234504267) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw108,pw108,![pw399,pw400,pw400,pw401]⟩

private def gap51Cap : ℚ := 4*(pw135.cert.values.hi)

private theorem gap51 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_uniform pw135 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000 : Fin 3 → ℚ := ![(-16413/524288:ℚ), (21677/131072:ℚ), (-14796467/16777216:ℚ)]

private def mixed_110000000000 : ℚ := (-102055/8192:ℚ)

private def form_110000000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000 mixed_110000000000

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000) (cross:=mixed_110000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000) (ps:=profiles) box_110000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt90 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw96,pw96,pw51] (by decide +kernel) (gx:=gap51Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def pw402 := cornerPower qLo qHi (33190639/33554432:ℚ) (9828706058677,9828706058681) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (2460945/33554432:ℚ) (159083630645,159083630653) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (1412369/33554432:ℚ) (65979021951,65979021956) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (30044911/33554432:ℚ) (8393732646840,8393732646853) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw108,pw94,![pw402,pw403,pw404,pw405]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw122.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001 : Fin 3 → ℚ := ![(-174845/262144:ℚ), (-9861/131072:ℚ), (-14670315/16777216:ℚ)]

private def mixed_110000000001 : ℚ := (129167/16384:ℚ)

private def form_110000000001 : CornerBilinear := cornerBilinearOf 2 shift_110000000001 mixed_110000000001

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001) (cross:=mixed_110000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001) (ps:=profiles) box_110000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt23 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw96,pw109,pw67] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def pw406 := cornerPower qLo qHi (32483301/33554432:ℚ) (9498790257455,9498790257461) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (1595419/33554432:ℚ) (80037317204,80037317210) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (2119707/33554432:ℚ) (125567890446,125567890453) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (30910437/33554432:ℚ) (8780200094632,8780200094643) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw108,pw135,![pw406,pw407,pw408,pw409]⟩

private def pw410 := cornerPower qLo qHi (2065171/2097152:ℚ) (9759377854087,9759377854092) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (64749/2097152:ℚ) (40371756191,40371756195) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (163053/2097152:ℚ) (174501566685,174501566693) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (1901331/2097152:ℚ) (8561003832264,8561003832276) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw94,pw135,![pw410,pw411,pw412,pw413]⟩

private def pw414 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap53Cap : ℚ := 4*(pw414.cert.values.hi)

private theorem gap53 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_uniform pw414 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100 : Fin 3 → ℚ := ![(-133847/524288:ℚ), (-205473/262144:ℚ), (-14679033/16777216:ℚ)]

private def mixed_1100000000100 : ℚ := (24675/2048:ℚ)

private def form_1100000000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100 mixed_1100000000100

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100) (cross:=mixed_1100000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100) (ps:=profiles) box_1100000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt94 pt41 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw109,pw96,pw67] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def pw415 := cornerPower qLo qHi (4161775/4194304:ℚ) (9877357078042,9877357078046) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (163601/4194304:ℚ) (58477341427,58477341432) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (294673/4194304:ℚ) (148604426498,148604426505) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (3768559/4194304:ℚ) (8439635199815,8439635199828) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw94,pw108,![pw415,pw416,pw417,pw418]⟩

private def pw419 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap54Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw419.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw419 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101 : Fin 3 → ℚ := ![(-7057/65536:ℚ), (-15969/131072:ℚ), (-1856571/2097152:ℚ)]

private def mixed_1100000000101 : ℚ := (21309/8192:ℚ)

private def form_1100000000101 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101 mixed_1100000000101

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101) (cross:=mixed_1100000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101) (ps:=profiles) box_1100000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt92 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw109,pw96,pw67] (by decide +kernel) (gx:=gap52Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def box_1100000000110 : RayRectangle := box_110000000011.half false false

private def pw420 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (16516291/16777216:ℚ) (9754624904088,9754624904093) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (785213/16777216:ℚ) (78059180329,78059180335) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (1047357/16777216:ℚ) (123229390338,123229390344) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (15205571/16777216:ℚ) (8556475265983,8556475265995) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw420,pw108,![pw421,pw422,pw423,pw424]⟩

private def pw425 := cornerPower qLo qHi (33476747/33554432:ℚ) (9963329908530,9963329908533) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (2174837/33554432:ℚ) (130783309502,130783309509) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (1650549/33554432:ℚ) (84464948961,84464948967) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (29806731/33554432:ℚ) (8288512417744,8288512417757) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw420,pw94,![pw425,pw426,pw427,pw428]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw122.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000110 : Fin 3 → ℚ := ![(-1191/65536:ℚ), (108923/524288:ℚ), (-15010477/16777216:ℚ)]

private def mixed_1100000000110 : ℚ := (-75/64:ℚ)

private def form_1100000000110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000110 mixed_1100000000110

private theorem check_1100000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000110) (cross:=mixed_1100000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000110) (ps:=profiles) box_1100000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt93 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw96,pw109,pw67] (by decide +kernel) (gx:=gap55Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_1100000000111 : RayRectangle := box_110000000011.half false true

private def box_11000000001110 : RayRectangle := box_1100000000111.half true false

private def box_110000000011100 : RayRectangle := box_11000000001110.half false false

private def pw429 := cornerPower qLo qHi (16626189/16777216:ℚ) (9857699213214,9857699213218) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (937459/16777216:ℚ) (103373759529,103373759535) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (15053325/16777216:ℚ) (8421086824199,8421086824212) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw420,pw420,![pw429,pw430,pw430,pw431]⟩

private def pw432 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (2072831/2097152:ℚ) (9816813898835,9816813898839) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (89857/2097152:ℚ) (67865285663,67865285668) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (139009/2097152:ℚ) (135513891617,135513891624) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (1892607/2097152:ℚ) (8498828513513,8498828513525) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw432,pw108,![pw433,pw434,pw435,pw436]⟩

private def pw437 := cornerPower qLo qHi (33392481/33554432:ℚ) (9923609595158,9923609595161) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (1734815/33554432:ℚ) (91400997780,91400997786) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (1996959/33554432:ℚ) (114239810194,114239810200) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (29984609/33554432:ℚ) (8367046871260,8367046871273) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw432,pw420,![pw437,pw438,pw439,pw440]⟩

private def pw441 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw442 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap56Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw442.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw442 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000011100 : Fin 3 → ℚ := ![(821/8192:ℚ), (43341/131072:ℚ), (-7554079/8388608:ℚ)]

private def mixed_110000000011100 : ℚ := (-7389/2048:ℚ)

private def form_110000000011100 : CornerBilinear := cornerBilinearOf 2 shift_110000000011100 mixed_110000000011100

private theorem check_110000000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011100) (cross:=mixed_110000000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011100) (ps:=profiles) box_110000000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt99 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw109,pw96,pw67] (by decide +kernel) (gx:=gap56Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_110000000011101 : RayRectangle := box_11000000001110.half false true

private theorem check_110000000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000011101) (main:=2) ![⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8497013663742,8497013663754),
    (9344872755736,9344872755750),
    (9487949407744,9487949407756)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001110 :=
  adaptiveCornerCheck_split box_11000000001110 false check_110000000011100 check_110000000011101

private def box_11000000001111 : RayRectangle := box_1100000000111.half true true

private theorem check_11000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001111 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001111) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9248618931175,9248618931191),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000111 :=
  adaptiveCornerCheck_split box_1100000000111 true check_11000000001110 check_11000000001111

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_split box_110000000011 false check_1100000000110 check_1100000000111

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def box_11000000010 : RayRectangle := box_1100000001.half false false

private def box_110000000100 : RayRectangle := box_11000000010.half false false

private def box_1100000001000 : RayRectangle := box_110000000100.half true false

private def pw443 := cornerPower qLo qHi (8224663/8388608:ℚ) (9692014096582,9692014096587) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (950377/8388608:ℚ) (316921719657,316921719667) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (163945/8388608:ℚ) (19557448850,19557448854) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (7438231/8388608:ℚ) (8264810112040,8264810112054) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw3,pw209,![pw443,pw444,pw445,pw446]⟩

private def pw447 := cornerPower qLo qHi (8222543/8388608:ℚ) (9688054800014,9688054800019) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (690353/8388608:ℚ) (190950174055,190950174063) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (297137/8388608:ℚ) (50192905156,50192905161) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (7567183/8388608:ℚ) (8493055296649,8493055296661) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw135,pw94,![pw447,pw448,pw449,pw450]⟩

private def pw451 := cornerPower qLo qHi (16621259/16777216:ℚ) (9853066759463,9853066759467) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (1728821/16777216:ℚ) (272702909819,272702909829) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (418101/16777216:ℚ) (28748143543,28748143547) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (14786251/16777216:ℚ) (8185516151559,8185516151573) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw135,pw209,![pw451,pw452,pw453,pw454]⟩

private def shift_1100000001000 : Fin 3 → ℚ := ![(4345/262144:ℚ), (200631/524288:ℚ), (-15150465/16777216:ℚ)]

private def mixed_1100000001000 : ℚ := (-28689/8192:ℚ)

private def form_1100000001000 : CornerBilinear := cornerBilinearOf 2 shift_1100000001000 mixed_1100000001000

private theorem check_1100000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001000) (cross:=mixed_1100000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001000) (ps:=profiles) box_1100000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt102 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw95,pw109,pw67] (by decide +kernel) (gx:=gap53Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1100000001001 : RayRectangle := box_110000000100.half true true

private theorem check_1100000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000001001) (main:=2) ![⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8207361466354,8207361466368),
    (9151649036351,9151649036368),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000100 :=
  adaptiveCornerCheck_split box_110000000100 true check_1100000001000 check_1100000001001

private def box_110000000101 : RayRectangle := box_11000000010.half false true

private theorem check_110000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000101) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8207361466354,8207361466368),
    (9053944576526,9053944576545),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000010 :=
  adaptiveCornerCheck_split box_11000000010 false check_110000000100 check_110000000101

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private theorem check_11000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000011) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def box_11000000100 : RayRectangle := box_1100000010.half true false

private def box_110000001000 : RayRectangle := box_11000000100.half false false

private def box_1100000010000 : RayRectangle := box_110000001000.half true false

private def box_11000000100000 : RayRectangle := box_1100000010000.half true false

private def pw455 := cornerPower qLo qHi (16455065/16777216:ℚ) (9697374104834,9697374104839) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (453223/16777216:ℚ) (32668726561,32668726565) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (1370727/16777216:ℚ) (188767419451,188767419459) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (15275417/16777216:ℚ) (8618853835221,8618853835232) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw94,pw414,![pw455,pw456,pw457,pw458]⟩

private def pw459 := cornerPower qLo qHi (2082943/2097152:ℚ) (9892825786830,9892825786834) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (30593/2097152:ℚ) (12302586265,12302586269) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (210817/2097152:ℚ) (262207089595,262207089604) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (1869951/2097152:ℚ) (8338143608545,8338143608559) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw209,pw414,![pw459,pw460,pw461,pw462]⟩

private def gap57Cap : ℚ := 4*(pw441.cert.values.hi)

private theorem gap57 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_uniform pw441 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100000 : Fin 3 → ℚ := ![(16219/65536:ℚ), (38305/131072:ℚ), (-15206231/16777216:ℚ)]

private def mixed_11000000100000 : ℚ := (-11211/2048:ℚ)

private def form_11000000100000 : CornerBilinear := cornerBilinearOf 2 shift_11000000100000 mixed_11000000100000

private theorem check_11000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100000) (cross:=mixed_11000000100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100000) (ps:=profiles) box_11000000100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt105 pt47 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw122,pw95,pw67] (by decide +kernel) (gx:=gap19Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_11000000100001 : RayRectangle := box_1100000010000.half true true

private def pw463 := cornerPower qLo qHi (33480395/33554432:ℚ) (9965050781937,9965050781940) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (598325/33554432:ℚ) (16912093964,16912093968) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (3219765/33554432:ℚ) (243571186043,243571186052) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (29810379/33554432:ℚ) (8290120290258,8290120290271) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw209,pw135,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap58Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw467.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw467 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100001 : Fin 3 → ℚ := ![(128031/524288:ℚ), (9967/32768:ℚ), (-7603897/8388608:ℚ)]

private def mixed_11000000100001 : ℚ := (-20701/4096:ℚ)

private def form_11000000100001 : CornerBilinear := cornerBilinearOf 2 shift_11000000100001 mixed_11000000100001

private theorem check_11000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100001) (cross:=mixed_11000000100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100001) (ps:=profiles) box_11000000100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt95 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw122,pw95,pw67] (by decide +kernel) (gx:=gap19Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private theorem check_1100000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000 :=
  adaptiveCornerCheck_split box_1100000010000 true check_11000000100000 check_11000000100001

private def box_1100000010001 : RayRectangle := box_110000001000.half true true

private def box_11000000100010 : RayRectangle := box_1100000010001.half false false

private def box_110000001000100 : RayRectangle := box_11000000100010.half true false

private def pw468 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (33170667/33554432:ℚ) (9819333787739,9819333787743) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (1170197/33554432:ℚ) (48970164238,48970164243) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (2480917/33554432:ℚ) (161134758006,161134758013) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (30287083/33554432:ℚ) (8501217838991,8501217839004) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw94,pw468,![pw469,pw470,pw471,pw472]⟩

private def pw473 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (16635465/16777216:ℚ) (9866417545905,9866417545909) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (403895/16777216:ℚ) (27215429438,27215429442) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (1452471/16777216:ℚ) (206918419336,206918419345) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (15062601/16777216:ℚ) (8429312918760,8429312918772) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw473,pw135,![pw474,pw475,pw476,pw477]⟩

private def pw478 := cornerPower qLo qHi (16703989/16777216:ℚ) (9930909993356,9930909993360) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (466443/16777216:ℚ) (34191886251,34191886256) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (1383947/16777216:ℚ) (191661084405,191661084413) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (15000053/16777216:ℚ) (8373901849433,8373901849446) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw473,pw468,![pw478,pw479,pw480,pw481]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw109.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw109 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap60Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw419.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw419 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001000100 : Fin 3 → ℚ := ![(6523/32768:ℚ), (39609/131072:ℚ), (-7584909/8388608:ℚ)]

private def mixed_110000001000100 : ℚ := (-9117/2048:ℚ)

private def form_110000001000100 : CornerBilinear := cornerBilinearOf 2 shift_110000001000100 mixed_110000001000100

private theorem check_110000001000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000100) (cross:=mixed_110000001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000100) (ps:=profiles) box_110000001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt108 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw109,pw96,pw67] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_110000001000101 : RayRectangle := box_11000000100010.half true true

private theorem check_110000001000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000101 :=
  adaptiveCornerCheck_omitted (r:=box_110000001000101) (main:=2) ![⟨(148795504765,148795504772),
    (1975308641971,1975308642033),
    (2250731490695,2250731490759)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8497013663742,8497013663754),
    (9344872755736,9344872755750),
    (9487949407744,9487949407756)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100010 :=
  adaptiveCornerCheck_split box_11000000100010 true check_110000001000100 check_110000001000101

private def box_11000000100011 : RayRectangle := box_1100000010001.half false true

private theorem check_11000000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000100011) (main:=2) ![⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9248618931175,9248618931191),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010001 :=
  adaptiveCornerCheck_split box_1100000010001 false check_11000000100010 check_11000000100011

private theorem check_110000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_split box_110000001000 true check_1100000010000 check_1100000010001

private def box_110000001001 : RayRectangle := box_11000000100.half false true

private theorem check_110000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_omitted (r:=box_110000001001) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (9053944576526,9053944576545),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 false check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half true true

private theorem check_11000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000101) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 true check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half true true

private theorem check_1100000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000011) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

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

private def box_1110 : RayRectangle := box_111.half true false

private def pw482 := cornerPower qLo qHi (17980691/16777216:ℚ) (11160558940522,11160558940533) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (1203475/16777216:ℚ) (153587062957,153587062964) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (7185133/16777216:ℚ) (2607846060203,2607846060229) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (9592083/16777216:ℚ) (4122494272865,4122494272893) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw482,pw483,pw484,pw485]⟩

private def pw486 := cornerPower qLo qHi (46482339/33554432:ℚ) (16762259221964,16762259222025) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (3849309/33554432:ℚ) (323261053130,323261053140) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (12927907/33554432:ℚ) (2205333031190,2205333031215) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw486,pw487,pw487,pw488]⟩

private def pw489 := cornerPower qLo qHi (42142319/33554432:ℚ) (14350314609662,14350314609700) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (8587887/33554432:ℚ) (1153236649218,1153236649237) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (24966545/33554432:ℚ) (6258991679843,6258991679865) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw489,pw490,pw491,pw490]⟩

private def pw492 := cornerPower qLo qHi (51354751/33554432:ℚ) (19631332818600,19631332818692) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (1023103/33554432:ℚ) (39579057399,39579057403) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (15754113/33554432:ℚ) (3016950297856,3016950297883) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw492,pw493,pw494,pw493]⟩

private def pw495 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_1110 : Fin 3 → ℚ := ![(2207671/8388608:ℚ), (-1720437/4194304:ℚ), (-13003229/16777216:ℚ)]

private def mixed_1110 : ℚ := (1308525/4194304:ℚ)

private def form_1110 : CornerBilinear := cornerBilinearOf 2 shift_1110 mixed_1110

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110) (cross:=mixed_1110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110) (ps:=profiles) box_1110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt112 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw495,pw172,pw60,pw17] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1111 : RayRectangle := box_111.half true true

private def pw496 := cornerPower qLo qHi (50333129/33554432:ℚ) (19015961800591,19015961800676) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (16775735/33554432:ℚ) (3332866972909,3332866972937) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (1481/33554432:ℚ) (1250774,1250777) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw496,pw497,pw498,pw498]⟩

private def pw499 := cornerPower qLo qHi (61976451/33554432:ℚ) (26445741826698,26445741826874) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (5132413/33554432:ℚ) (510007696408,510007696421) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw499,pw500,pw500,pw500]⟩

private def pw501 := cornerPower (2-qHi) (2-qLo) (8/15:ℚ) (7703609050871,7703609050926) (by decide +kernel)

private def shift_1111 : Fin 3 → ℚ := ![(5143553/4194304:ℚ), (1413591/1048576:ℚ), (-27752831/16777216:ℚ)]

private def mixed_1111 : ℚ := (-3385455/2097152:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 2 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt115 pt114 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw501,pw16,pw16,pw256] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)], ![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)], ![(28891003/65536000:ℚ), (609604679/1677721600:ℚ), (1642536221/8388608000:ℚ)], ![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(115563997/262144000:ℚ), (1657181087/4194304000:ℚ), (688098961/4194304000:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)], ![(3963534373/8388608000:ℚ), (304887571/838860800:ℚ), (1376197917/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1101Ray2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(17/90:ℚ), (13/36:ℚ), (9/20:ℚ), (0:ℚ)], ![(187/1000:ℚ), (143/400:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (13/36:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (143/400:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (13/36:ℚ), (17/90:ℚ)], ![(28891003/65536000:ℚ), (609604679/1677721600:ℚ), (1642536221/8388608000:ℚ)], ![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(115563997/262144000:ℚ), (1657181087/4194304000:ℚ), (688098961/4194304000:ℚ)], ![(1909/3960:ℚ), (13/36:ℚ), (69/440:ℚ)], ![(3963534373/8388608000:ℚ), (304887571/838860800:ℚ), (1376197917/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1101Ray2.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

