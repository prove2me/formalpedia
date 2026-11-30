-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:00:44.750832+00:00
-- url     : https://prove2.me/submissions/70490309-f7d4-4ad2-b1f6-8c6dd40be189

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

private theorem rpow_three_halves_le_of_cube_le_sq {z bound : ℝ}
    (hz : 0 ≤ z) (hbound : 0 ≤ bound) (h : z ^ 3 ≤ bound ^ 2) :
    z ^ (3 / 2 : ℝ) ≤ bound := by
  have hpow : (z ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = z ^ (3 : ℕ) := by
    calc
      (z ^ (3 / 2 : ℝ)) ^ (2 : ℕ) =
          (z ^ (3 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = z ^ (3 : ℝ) := by rw [← Real.rpow_mul hz]; norm_num
      _ = z ^ (3 : ℕ) := Real.rpow_natCast z 3
  exact (sq_le_sq₀ (Real.rpow_nonneg hz _) hbound).mp (hpow.symm ▸ h)

theorem moment_omitted_residual_nonpos_of_power_bounds {q cap budget : ℝ}
    (x beta lower upper : Fin 3 → ℝ)
    (hq : 3 / 2 ≤ q) (hq' : q ≤ 2)
    (hunit : ∀ j, |x j| ≤ 1) (hnonneg : ∀ j, 0 ≤ lower j)
    (hlower : ∀ j, lower j ≤ |x j|) (hupper : ∀ j, |x j| ≤ upper j)
    (hraw : |x 2 - x 0 - x 1| ≤ cap) (hbudget : 0 ≤ budget)
    (hcap : (cap ≤ 1 ∧ cap ^ 3 ≤ budget ^ 2) ∨ (1 ≤ cap ∧ cap ^ 2 ≤ budget))
    (hbound : budget ≤ ∑ j, if 0 ≤ beta j then beta j * lower j ^ 2 else beta j * upper j) :
    moment q (x 2 - x 0 - x 1) - (∑ j, beta j * moment q (x j)) ≤ 0 := by
  have hcap₀ := (abs_nonneg _).trans hraw
  have hmoment : moment q (x 2 - x 0 - x 1) ≤ budget := by
    unfold moment
    apply (Real.rpow_le_rpow (abs_nonneg _) hraw (by linarith only [hq])).trans
    rcases hcap with ⟨hunit', hcube⟩ | ⟨hone, hsquare⟩
    · exact (Real.rpow_le_rpow_of_exponent_ge' hcap₀ hunit' (by norm_num) hq).trans
        (rpow_three_halves_le_of_cube_le_sq hcap₀ hbudget hcube)
    · exact (Real.rpow_le_rpow_of_exponent_le hone hq').trans
        (by simpa only [Real.rpow_two] using hsquare)
  have hsum : (∑ j, if 0 ≤ beta j then beta j * lower j ^ 2 else beta j * upper j) ≤
      ∑ j, beta j * moment q (x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hsign : 0 ≤ beta j
    · rw [if_pos hsign]
      apply mul_le_mul_of_nonneg_left _ hsign
      unfold moment
      have hl := (sq_le_sq₀ (hnonneg j) (abs_nonneg _)).mpr (hlower j)
      have hr := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j)) (hunit j)
        (by linarith only [hq]) hq'
      exact hl.trans (by simpa only [Real.rpow_two] using hr)
    · rw [if_neg hsign]
      apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hsign)
      unfold moment
      have hr := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j)) (hunit j)
        (by norm_num : (0 : ℝ) ≤ 1) (by linarith only [hq] : (1 : ℝ) ≤ q)
      exact (by simpa only [Real.rpow_one] using hr : |x j| ^ q ≤ |x j|).trans (hupper j)
  exact sub_nonpos.mpr (hmoment.trans (hbound.trans hsum))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private def monotoneRayBounds (r : RayRectangle) (main : Fin 3) : Fin 3 → RatInterval :=
  let unit : RatInterval := ⟨1, 1⟩
  ![![unit, r.horizontal, r.vertical], ![r.horizontal, unit, r.vertical],
    ![r.horizontal, r.vertical, unit]] main

private def minimumMagnitude (r : RatInterval) : ℚ := max 0 (max r.lo (-r.hi))

private def maximumMagnitude (r : RatInterval) : ℚ := max (-r.lo) r.hi

private theorem magnitude_contains {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    0 ≤ (minimumMagnitude r : ℝ) ∧ (minimumMagnitude r : ℝ) ≤ |x| ∧
      |x| ≤ (maximumMagnitude r : ℝ) := by
  unfold minimumMagnitude maximumMagnitude
  push_cast
  refine ⟨le_max_left _ _, max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self _))
    ((neg_le_neg hx.2).trans (neg_le_abs _))), abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hx.1, le_max_left (-(r.lo : ℝ)) (r.hi : ℝ)]
  · exact hx.2.trans (le_max_right _ _)

private def omittedRayBounds (r : Fin 3 → RatInterval) : RatInterval :=
  ⟨(r 2).lo - (r 0).hi - (r 1).hi, (r 2).hi - (r 0).lo - (r 1).lo⟩

private def monotoneBudget (p : RayProfile) (r : Fin 3 → RatInterval) : ℚ :=
  ∑ j, if 0 ≤ p.omittedBeta j then p.omittedBeta j * minimumMagnitude (r j) ^ 2
    else p.omittedBeta j * maximumMagnitude (r j)

def OmittedMonotoneValid (r : RayRectangle) (main : Fin 3) (p : RayProfile) : Prop :=
  let ranges := monotoneRayBounds r main
  let cap := maximumMagnitude (omittedRayBounds ranges)
  let budget := monotoneBudget p ranges
  (∀ j, maximumMagnitude (ranges j) ≤ 1) ∧ 0 ≤ budget ∧
    ((cap ≤ 1 ∧ cap ^ 3 ≤ budget ^ 2) ∨ (1 ≤ cap ∧ cap ^ 2 ≤ budget))

instance (r : RayRectangle) (main : Fin 3) (p : RayProfile) :
    Decidable (OmittedMonotoneValid r main p) := by
  unfold OmittedMonotoneValid
  infer_instance

theorem omitted_residual_nonpos_of_monotone_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} (hq : 3 / 2 ≤ q) (hq' : q ≤ 2) (valid : OmittedMonotoneValid r main p)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  change moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have hcontains (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have hargs : ((omittedRayBounds ranges).Contains (z 2 - z 0 - z 1)) := by
    have h₀ := hcontains 0
    have h₁ := hcontains 1
    have h₂ := hcontains 2
    change ((ranges 2).lo - (ranges 0).hi - (ranges 1).hi : ℚ) ≤
      z 2 - z 0 - z 1 ∧ z 2 - z 0 - z 1 ≤
        ((ranges 2).hi - (ranges 0).lo - (ranges 1).lo : ℚ)
    push_cast
    exact ⟨by linarith only [h₂.1, h₀.2, h₁.2], by linarith only [h₂.2, h₀.1, h₁.1]⟩
  have hbudget : (monotoneBudget p ranges : ℝ) =
      ∑ j, if 0 ≤ (p.omittedBeta j : ℝ) then
        (p.omittedBeta j : ℝ) * (minimumMagnitude (ranges j) : ℝ) ^ 2
      else (p.omittedBeta j : ℝ) * (maximumMagnitude (ranges j) : ℝ) := by
    unfold monotoneBudget
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases s : 0 ≤ p.omittedBeta j
    · simp [s, show (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
    · simp [s, show ¬ (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
  exact moment_omitted_residual_nonpos_of_power_bounds z (fun j => (p.omittedBeta j : ℝ))
    (fun j => minimumMagnitude (ranges j)) (fun j => maximumMagnitude (ranges j))
    hq hq'
    (fun j => (magnitude_contains (hcontains j)).2.2.trans (by exact_mod_cast valid.1 j))
    (fun j => (magnitude_contains (hcontains j)).1)
    (fun j => (magnitude_contains (hcontains j)).2.1)
    (fun j => (magnitude_contains (hcontains j)).2.2)
    (magnitude_contains hargs).2.2 (by exact_mod_cast valid.2.1)
    (by exact_mod_cast valid.2.2) hbudget.le


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem rpow_ratio_pow {z : ℝ} {m n : ℕ} (hz : 0 ≤ z) (hn : n ≠ 0) :
    (z ^ ((m : ℝ) / (n : ℝ))) ^ n = z ^ m := by
  have hcast : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  calc
    (z ^ ((m : ℝ) / (n : ℝ))) ^ n =
        (z ^ ((m : ℝ) / (n : ℝ))) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    _ = z ^ (m : ℝ) := by rw [← Real.rpow_mul hz, div_mul_cancel₀ _ hcast]
    _ = z ^ m := Real.rpow_natCast z m

theorem rpow_ratio_le_iff {z bound : ℝ} {m n : ℕ}
    (hz : 0 ≤ z) (hb : 0 ≤ bound) (hn : n ≠ 0) :
    z ^ ((m : ℝ) / (n : ℝ)) ≤ bound ↔ z ^ m ≤ bound ^ n := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hz _) hb hn, rpow_ratio_pow hz hn]

theorem le_rpow_ratio_iff {z bound : ℝ} {m n : ℕ}
    (hz : 0 ≤ z) (hb : 0 ≤ bound) (hn : n ≠ 0) :
    bound ≤ z ^ ((m : ℝ) / (n : ℝ)) ↔ bound ^ n ≤ z ^ m := by
  rw [← pow_le_pow_iff_left₀ hb (Real.rpow_nonneg hz _) hn, rpow_ratio_pow hz hn]

theorem moment_omitted_residual_nonpos_of_rational_powers {q cap budget : ℝ}
    (x beta lo hi lower upper : Fin 3 → ℝ)
    (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, hi j ≤ 1)
    (hLower : ∀ j, lo j ≤ |x j|) (hUpper : ∀ j, |x j| ≤ hi j)
    (hLowerPower : ∀ j, 0 ≤ lower j ∧ lower j ^ 5 ≤ lo j ^ 8)
    (hUpperPower : ∀ j, 0 ≤ upper j ∧ hi j ^ 19 ≤ upper j ^ 12)
    (hraw : |x 2 - x 0 - x 1| ≤ cap) (hbudget : 0 ≤ budget)
    (hcap : (cap ≤ 1 ∧ cap ^ 19 ≤ budget ^ 12) ∨ (1 ≤ cap ∧ cap ^ 8 ≤ budget ^ 5))
    (hbudgetLower : budget ≤ ∑ j, if 0 ≤ beta j then beta j * lower j else beta j * upper j) :
    moment q (x 2 - x 0 - x 1) - (∑ j, beta j * moment q (x j)) ≤ 0 := by
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hcap₀ := (abs_nonneg _).trans hraw
  have hmoment : moment q (x 2 - x 0 - x 1) ≤ budget := by
    unfold moment
    apply (Real.rpow_le_rpow (abs_nonneg _) hraw hq₀).trans
    rcases hcap with ⟨hcap₁, hproof⟩ | ⟨hcap₁, hproof⟩
    · have hratio : cap ^ (19 / 12 : ℝ) ≤ budget := by
        exact (rpow_ratio_le_iff (m:=19) (n:=12) hcap₀ hbudget (by decide)).mpr hproof
      exact (Real.rpow_le_rpow_of_exponent_ge' hcap₀ hcap₁ (by norm_num) hq).trans hratio
    · have hratio : cap ^ (8 / 5 : ℝ) ≤ budget := by
        exact (rpow_ratio_le_iff (m:=8) (n:=5) hcap₀ hbudget (by decide)).mpr hproof
      exact (Real.rpow_le_rpow_of_exponent_le hcap₁ hq').trans hratio
  have hsum : (∑ j, if 0 ≤ beta j then beta j * lower j else beta j * upper j) ≤
      ∑ j, beta j * moment q (x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hsign : 0 ≤ beta j
    · rw [if_pos hsign]
      apply mul_le_mul_of_nonneg_left _ hsign
      have hratio : lower j ≤ lo j ^ (8 / 5 : ℝ) := by
        exact (le_rpow_ratio_iff (m:=8) (n:=5) (hlo j) (hLowerPower j).1 (by decide)).mpr
          (hLowerPower j).2
      have hbase := Real.rpow_le_rpow (hlo j) (hLower j) (by norm_num : 0 ≤ (8 / 5 : ℝ))
      have hexponent := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j))
        ((hUpper j).trans (hhi j)) hq₀ hq'
      exact hratio.trans (hbase.trans hexponent)
    · rw [if_neg hsign]
      apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hsign)
      have hratio : hi j ^ (19 / 12 : ℝ) ≤ upper j := by
        exact (rpow_ratio_le_iff (m:=19) (n:=12) ((abs_nonneg _).trans (hUpper j))
          (hUpperPower j).1 (by decide)).mpr (hUpperPower j).2
      have hexponent := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j))
        ((hUpper j).trans (hhi j)) (by norm_num) hq
      have hbase := Real.rpow_le_rpow (abs_nonneg (x j)) (hUpper j)
        (by norm_num : 0 ≤ (19 / 12 : ℝ))
      exact hexponent.trans (hbase.trans hratio)
  exact sub_nonpos.mpr (hmoment.trans (hbudgetLower.trans hsum))


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def pairedMomentResidual (q C t a b c : ℝ) : ℝ :=
  (1-C)*moment q c+moment q (a+b-c)-
    (1-C*t)*moment q a-(1-C*(1-t))*moment q b

theorem pairedMomentResidual_neg (q C t a b c : ℝ) :
    pairedMomentResidual q C t (-a) (-b) (-c)=pairedMomentResidual q C t a b c := by
  unfold pairedMomentResidual
  rw [show -a + -b - -c= -(a+b-c) by ring]
  simp only [moment,abs_neg]

/-- Two complementary interpolation points give one joint Jensen gap. -/
theorem pairedMomentResidual_le_jensen {q C t a b c θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC : C≤1) (ha : |a|≤1) (hb : |b|≤1)
    (hθ : 0≤θ) (hθ₁ : θ≤1) (hc : c=θ*a+(1-θ)*b) :
    pairedMomentResidual q C t a b c ≤
      C*(t-θ)*(moment q a-moment q b)-
        q*(q-1)*(2-C)/2*(θ*(1-θ)*(a-b)^2) := by
  have H₀ := moment_jensen_gap_lower hq hq₂ (B:=1) zero_lt_one ha hb hθ hθ₁
  have H₁ := moment_jensen_gap_lower hq hq₂ (B:=1) zero_lt_one ha hb
    (sub_nonneg.mpr hθ₁) (sub_le_self 1 hθ)
  simp only [Real.one_rpow,mul_one,sub_sub_cancel] at H₀ H₁
  change q*(q-1)/2*θ*(1-θ)*(b-a)^2≤
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) at H₀
  rw [←hc] at H₀
  rw [show (1-θ)*a+θ*b=a+b-c by rw [hc]; ring] at H₁
  have H := add_le_add (mul_le_mul_of_nonneg_left H₀ (sub_nonneg.mpr hC)) H₁
  unfold pairedMomentResidual
  linarith only [H]

theorem pairedMomentResidual_nonpos_of_convex_wedge {q C t a b c θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC₀ : 0≤C) (hC₁ : C≤1) (ha : |a|≤1) (hb : |b|≤1)
    (hθ : 0≤θ) (hθ₁ : θ≤1) (hc : c=θ*a+(1-θ)*b)
    (hw : (t≤θ ∧ |b|≤|a|) ∨ (θ≤t ∧ |a|≤|b|)) :
    pairedMomentResidual q C t a b c≤0 := by
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have gap : 0≤q*(q-1)*(2-C)/2*(θ*(1-θ)*(a-b)^2) := by
    have hC₂ : 0≤2-C := by linarith only [hC₁]
    positivity
  have mismatch : C*(t-θ)*(moment q a-moment q b)≤0 := by
    rcases hw with ⟨ht,hm⟩ | ⟨ht,hm⟩
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC₀ (sub_nonpos.mpr ht))
        (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hm hq₀))
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hC₀ (sub_nonneg.mpr ht))
        (sub_nonpos.mpr (Real.rpow_le_rpow (abs_nonneg a) hm hq₀))
  exact (pairedMomentResidual_le_jensen hq hq₂ hC₁ ha hb hθ hθ₁ hc).trans
    (sub_nonpos.mpr (mismatch.trans gap))

private theorem moment_abs_difference_le_sub {q a b : ℝ} (hq : 1<q)
    (ha : |a|≤1) (hb : |b|≤1) :
    |moment q a-moment q b|≤q*|a-b| := by
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have bound (z : ℝ) (hz : z∈Icc (-1:ℝ) 1) : ‖q*signedMoment q z‖≤q := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hq₀]
    refine mul_le_of_le_one_right hq₀ ?_
    unfold signedMoment
    split
    · rename_i h
      rw [abs_of_nonneg (Real.rpow_nonneg h _)]
      exact Real.rpow_le_one h hz.2 (sub_nonneg.mpr hq.le)
    · rename_i h
      have hneg : 0≤-z := neg_nonneg.mpr (le_of_not_ge h)
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg hneg _)]
      exact Real.rpow_le_one hneg (neg_le.mp hz.1) (sub_nonneg.mpr hq.le)
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hasDerivAt_moment hq z).hasDerivWithinAt) bound (convex_Icc (-1:ℝ) 1)
    (abs_le.mp hb) (abs_le.mp ha)

theorem moment_abs_difference_le {q a b : ℝ} (hq : 1<q) (ha : |a|≤1) (hb : |b|≤1) :
    |moment q a-moment q b|≤q*min |a-b| |a+b| := by
  rw [mul_min_of_nonneg _ _ (zero_lt_one.trans hq).le]
  refine le_min (moment_abs_difference_le_sub hq ha hb) ?_
  simpa only [moment,abs_neg,sub_neg_eq_add] using
    (moment_abs_difference_le_sub hq ha (show |-b|≤1 by simpa only [abs_neg] using hb))

private theorem capped_product_le {C Cmax q δ s m g : ℝ} (hC : 0≤C) (hCmax : C≤Cmax)
    (hq : 0≤q) (hm : 0≤m) (hm' : m≤q*δ) (hg : 0≤g) (hs : Cmax*s*δ≤g) :
    C*s*m≤q*g := by
  by_cases hsign : 0≤s
  · calc
      _ ≤ (Cmax*s)*m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCmax hsign) hm
      _ ≤ (Cmax*s)*(q*δ) :=
        mul_le_mul_of_nonneg_left hm' (mul_nonneg (hC.trans hCmax) hsign)
      _ = q*(Cmax*s*δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hq
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hC (le_of_not_ge hsign)) hm).trans (mul_nonneg hq hg)

/-- Certify the fixed center with rational data for the two possible signs of the mismatch. -/
theorem pairedMomentResidual_nonpos_of_order {q C Cmax t tLo tHi a b c κ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hC : 0≤C) (hCmax : C≤Cmax) (hC₁ : Cmax≤1)
    (ha : |a|≤1) (hb : |b|≤1) (hbc : b≤c) (hca : c≤a)
    (htLo : tLo≤t) (htHi : t≤tHi) (hκ : 0≤κ) (hκq : κ≤q-1)
    (hFirst : 0<a+b →
      Cmax*(tHi*(a-b)-(c-b))≤(2-Cmax)*κ/2*(c-b)*(a-c))
    (hSecond : a+b<0 →
      Cmax*((c-b)-tLo*(a-b))≤(2-Cmax)*κ/2*(c-b)*(a-c)) :
    pairedMomentResidual q C t a b c≤0 := by
  rcases (hbc.trans hca).eq_or_lt with hab | hab
  · have hc := le_antisymm hca (hab ▸ hbc)
    subst a
    subst c
    rw [pairedMomentResidual,add_sub_cancel_right]
    ring_nf <;> exact le_rfl
  let δ := a-b
  let θ := (c-b)/δ
  let g := (2-Cmax)*κ/2*(c-b)*(a-c)
  have hδ : 0<δ := sub_pos.mpr hab
  have hθ : 0≤θ := div_nonneg (sub_nonneg.mpr hbc) hδ.le
  have hθ₁ : θ≤1 := (div_le_one hδ).mpr (sub_le_sub_right hca b)
  have hθδ : θ*δ=c-b := div_mul_cancel₀ _ hδ.ne'
  have hc : c=θ*a+(1-θ)*b := by
    calc
      c = b+(c-b) := by ring
      _ = b+θ*δ := by rw [hθδ]
      _ = _ := by dsimp only [δ]; ring
  have hv : (1-θ)*δ=a-c := by
    calc
      _ = δ-θ*δ := by ring
      _ = _ := by rw [hθδ]; dsimp only [δ]; ring
  have hdist : θ*(1-θ)*(a-b)^2=(c-b)*(a-c) := by
    change θ*(1-θ)*δ^2=_
    rw [show θ*(1-θ)*δ^2=(θ*δ)*((1-θ)*δ) by ring,hθδ,hv]
  have hq₀ : 0≤q := (zero_lt_one.trans hq).le
  have hdelta : |moment q a-moment q b|≤q*δ := by
    simpa only [δ,abs_of_pos (sub_pos.mpr hab)] using moment_abs_difference_le_sub hq ha hb
  have hCmax₀ := hC.trans hCmax
  have hg : 0≤g := by
    dsimp only [g]
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hC₁]) hκ)
      (by norm_num)) (sub_nonneg.mpr hbc)) (sub_nonneg.mpr hca)
  have hmismatch : C*(t-θ)*(moment q a-moment q b)≤q*g := by
    rcases lt_trichotomy 0 (a+b) with hsign | hsign | hsign
    · have hmag : |b|≤|a| := abs_le.mpr
        ⟨(neg_le_neg (le_abs_self a)).trans (by linarith only [hsign]),
          hab.le.trans (le_abs_self a)⟩
      have hm : 0≤moment q a-moment q b :=
        sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg b) hmag hq₀)
      have hs : Cmax*(t-θ)*δ≤g := by
        calc
          _ = Cmax*(t*δ-(c-b)) := by
            rw [mul_assoc,show (t-θ)*δ=t*δ-θ*δ by ring,hθδ]
          _ ≤ Cmax*(tHi*δ-(c-b)) := by gcongr
          _ ≤ _ := hFirst hsign
      exact capped_product_le hC hCmax hq₀ hm (by simpa only [abs_of_nonneg hm] using hdelta) hg hs
    · have hs : a= -b := by linarith only [hsign]
      have hm : moment q a=moment q b := by simp only [hs,moment,abs_neg]
      simpa only [hm,sub_self,mul_zero] using mul_nonneg hq₀ hg
    · have hmag : |a|≤|b| := abs_le.mpr
        ⟨(neg_abs_le b).trans hab.le,(show a≤ -b by linarith only [hsign]).trans (neg_le_abs b)⟩
      have hm : 0≤moment q b-moment q a :=
        sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg a) hmag hq₀)
      have hm' : moment q b-moment q a≤q*δ := by
        have E : moment q a-moment q b= -(moment q b-moment q a) := by ring
        simpa only [E,abs_neg,abs_of_nonneg hm] using hdelta
      have hs : Cmax*(θ-t)*δ≤g := by
        calc
          _ = Cmax*((c-b)-t*δ) := by
            rw [mul_assoc,show (θ-t)*δ=θ*δ-t*δ by ring,hθδ]
          _ ≤ Cmax*((c-b)-tLo*δ) := by gcongr
          _ ≤ _ := hSecond hsign
      calc
        _ = C*(θ-t)*(moment q b-moment q a) := by ring
        _ ≤ _ := capped_product_le hC hCmax hq₀ hm hm' hg hs
  have hbudget : q*g≤q*(q-1)*(2-C)/2*((c-b)*(a-c)) := by
    dsimp only [g]
    have hscale : (2-Cmax)*κ≤(2-C)*(q-1) :=
      mul_le_mul (by linarith only [hCmax]) hκq hκ (by linarith only [hCmax,hC₁])
    have hprod := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hca)
    calc
      _ = q*((2-Cmax)*κ/2*((c-b)*(a-c))) := by ring
      _ ≤ q*((2-C)*(q-1)/2*((c-b)*(a-c))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hscale (by norm_num)) hprod) hq₀
      _ = _ := by ring
  have H := pairedMomentResidual_le_jensen (t:=t) hq hq₂ (hCmax.trans hC₁) ha hb hθ hθ₁ hc
  rw [hdist] at H
  exact H.trans (sub_nonpos.mpr (hmismatch.trans hbudget))

def pairedQuadratic (α β γ η ζ a b c : ℝ) : ℝ :=
  α*(c-b)*(a-c)+β*a+γ*b+η*c+ζ

private theorem concaveOn_pairedQuadratic_left (α β γ η ζ b c l h : ℝ) :
    ConcaveOn ℝ (Icc l h) (fun a => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t _ _ hst
  simp only [smul_eq_mul,pairedQuadratic]
  rw [show t=1-s by linarith only [hst]]
  ring_nf
  exact le_rfl

private theorem concaveOn_pairedQuadratic_right (α β γ η ζ a c l h : ℝ) :
    ConcaveOn ℝ (Icc l h) (fun b => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t _ _ hst
  simp only [smul_eq_mul,pairedQuadratic]
  rw [show t=1-s by linarith only [hst]]
  ring_nf
  exact le_rfl

private theorem concaveOn_pairedQuadratic_middle (α β γ η ζ a b l h : ℝ) (hα : 0≤α) :
    ConcaveOn ℝ (Icc l h) (fun c => pairedQuadratic α β γ η ζ a b c) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t hs ht hst
  simp only [smul_eq_mul]
  calc
    _ ≤ s*pairedQuadratic α β γ η ζ a b x+t*pairedQuadratic α β γ η ζ a b y+
          α*s*t*(x-y)^2 := le_add_of_nonneg_right (by positivity)
    _ = _ := by
      simp only [pairedQuadratic]
      rw [show t=1-s by linarith only [hst]]
      ring

private theorem nonneg_of_interval_endpoints {f : ℝ → ℝ} {l h x : ℝ}
    (hc : ConcaveOn ℝ (Icc l h) f) (hx : x∈Icc l h) (hl : 0≤f l) (hh : 0≤f h) :
    0≤f x := by
  have hlo : l≤h := hx.1.trans hx.2
  exact (le_min hl hh).trans (hc.min_le_of_mem_Icc ⟨le_rfl,hlo⟩ ⟨hlo,le_rfl⟩ hx)

/-- A singleton interval fixes one ray coordinate, leaving four rectangle corners. -/
theorem pairedQuadratic_nonneg_of_corners {α β γ η ζ a b c aLo aHi bLo bHi cLo cHi : ℝ}
    (hα : 0≤α) (ha : a∈Icc aLo aHi) (hb : b∈Icc bLo bHi) (hc : c∈Icc cLo cHi)
    (corners : ∀ x y z : ℝ, (x=aLo ∨ x=aHi) → (y=bLo ∨ y=bHi) → (z=cLo ∨ z=cHi) →
      0≤pairedQuadratic α β γ η ζ x y z) :
    0≤pairedQuadratic α β γ η ζ a b c := by
  have alongC (x y : ℝ) (hx : x=aLo ∨ x=aHi) (hy : y=bLo ∨ y=bHi) :
      0≤pairedQuadratic α β γ η ζ x y c :=
    nonneg_of_interval_endpoints (f:=fun z => pairedQuadratic α β γ η ζ x y z)
      (concaveOn_pairedQuadratic_middle α β γ η ζ x y cLo cHi hα) hc
      (corners x y cLo hx hy (Or.inl rfl)) (corners x y cHi hx hy (Or.inr rfl))
  have alongB (x : ℝ) (hx : x=aLo ∨ x=aHi) :
      0≤pairedQuadratic α β γ η ζ x b c :=
    nonneg_of_interval_endpoints (f:=fun y => pairedQuadratic α β γ η ζ x y c)
      (concaveOn_pairedQuadratic_right α β γ η ζ x c bLo bHi) hb
      (alongC x bLo hx (Or.inl rfl)) (alongC x bHi hx (Or.inr rfl))
  exact nonneg_of_interval_endpoints (f:=fun x => pairedQuadratic α β γ η ζ x b c)
    (concaveOn_pairedQuadratic_left α β γ η ζ b c aLo aHi) ha
    (alongB aLo (Or.inl rfl)) (alongB aHi (Or.inr rfl))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def pairedRayCoordinates (omitted : Fin 3) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![![z 1, -z 2, -z 0], ![z 0, -z 2, -z 1], ![z 0, z 1, z 2]] omitted

def pairedRayIndex (omitted : Fin 3) : Fin 3 → Fin 3 :=
  ![![1, 2, 0], ![0, 2, 1], ![0, 1, 2]] omitted

theorem pairedRay_magnitude (omitted j : Fin 3) (z : Fin 3 → ℝ) :
    |pairedRayCoordinates omitted z j| = |z (pairedRayIndex omitted j)| := by
  fin_cases omitted <;> fin_cases j <;>
    simp [pairedRayCoordinates, pairedRayIndex, Matrix.cons_val_two]

theorem omitted_residual_eq_paired {q C t : ℝ} (z beta : Fin 3 → ℝ) (omitted : Fin 3)
    (hsum : (∑ j, beta j) = 1)
    (hC : C = 1 + beta (pairedRayIndex omitted 2))
    (ht : C * t = 1 - beta (pairedRayIndex omitted 0)) :
    moment q (z 2 - z 0 - z 1) - (∑ j, beta j * moment q (z j)) =
      let w := pairedRayCoordinates omitted z
      pairedMomentResidual q C t (w 0) (w 1) (w 2) := by
  let w := pairedRayCoordinates omitted z
  let b := fun j => beta (pairedRayIndex omitted j)
  change _ = pairedMomentResidual q C t (w 0) (w 1) (w 2)
  have hsum' : b 0 + b 1 + b 2 = 1 := by
    rw [Fin.sum_univ_three] at hsum
    fin_cases omitted <;> simp [b, pairedRayIndex, Matrix.cons_val_two] <;>
      linarith only [hsum]
  have hraw : w 0 + w 1 - w 2 = -(z 2 - z 0 - z 1) := by
    fin_cases omitted <;> simp [w, pairedRayCoordinates, Matrix.cons_val_two] <;> ring
  have hm (j : Fin 3) : moment q (w j) = moment q (z (pairedRayIndex omitted j)) := by
    unfold moment
    rw [pairedRay_magnitude]
  have hsumMoment :
      b 0 * moment q (w 0) + b 1 * moment q (w 1) + b 2 * moment q (w 2) =
        ∑ j, beta j * moment q (z j) := by
    rw [hm, hm, hm, Fin.sum_univ_three]
    fin_cases omitted <;> simp [b, pairedRayIndex, Matrix.cons_val_two] <;> ring
  have hFirst : 1 - C * t = b 0 := by linarith only [ht]
  have hSecond : 1 - C * (1 - t) = b 1 := by
    rw [mul_sub, mul_one]
    linarith only [hC, ht, hsum']
  have hThird : 1 - C = - b 2 := by linarith only [hC]
  unfold pairedMomentResidual
  rw [hraw, moment_even, hFirst, hSecond, hThird, ← hsumMoment]
  ring


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

private def rationalRayPowerBounds (r : RayRectangle) (main : Fin 3)
    (lower upper : Fin 3 → ℚ) : Prop :=
  let ranges := monotoneRayBounds r main
  ∀ j, maximumMagnitude (ranges j) ≤ 1 ∧
    (0 ≤ lower j ∧ lower j ^ 5 ≤ minimumMagnitude (ranges j) ^ 8) ∧
    (0 ≤ upper j ∧ maximumMagnitude (ranges j) ^ 19 ≤ upper j ^ 12)

private instance (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ) :
    Decidable (rationalRayPowerBounds r main lower upper) := by
  unfold rationalRayPowerBounds
  infer_instance

private def rationalRayBudget (p : RayProfile) (lower upper : Fin 3 → ℚ) : ℚ :=
  ∑ j, if 0 ≤ p.omittedBeta j then p.omittedBeta j * lower j else p.omittedBeta j * upper j

private def rationalOmittedValid (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ)
    (p : RayProfile) : Prop :=
  let cap := maximumMagnitude (omittedRayBounds (monotoneRayBounds r main))
  let budget := rationalRayBudget p lower upper
  0 ≤ budget ∧ ((cap ≤ 1 ∧ cap ^ 19 ≤ budget ^ 12) ∨ (1 ≤ cap ∧ cap ^ 8 ≤ budget ^ 5))

private instance (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ) (p : RayProfile) :
    Decidable (rationalOmittedValid r main lower upper p) := by
  unfold rationalOmittedValid
  infer_instance

private theorem omitted_residual_nonpos_of_rational_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} {lower upper : Fin 3 → ℚ} (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (powers : rationalRayPowerBounds r main lower upper)
    (valid : rationalOmittedValid r main lower upper p)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  change moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have hcontains (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have hargs : ((omittedRayBounds ranges).Contains (z 2 - z 0 - z 1)) := by
    have h₀ := hcontains 0
    have h₁ := hcontains 1
    have h₂ := hcontains 2
    change ((ranges 2).lo - (ranges 0).hi - (ranges 1).hi : ℚ) ≤
      z 2 - z 0 - z 1 ∧ z 2 - z 0 - z 1 ≤
        ((ranges 2).hi - (ranges 0).lo - (ranges 1).lo : ℚ)
    push_cast
    exact ⟨by linarith only [h₂.1, h₀.2, h₁.2], by linarith only [h₂.2, h₀.1, h₁.1]⟩
  have hbudget : (rationalRayBudget p lower upper : ℝ) =
      ∑ j, if 0 ≤ (p.omittedBeta j : ℝ) then (p.omittedBeta j : ℝ) * (lower j : ℝ)
        else (p.omittedBeta j : ℝ) * (upper j : ℝ) := by
    unfold rationalRayBudget
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases s : 0 ≤ p.omittedBeta j
    · simp [s, show (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
    · simp [s, show ¬ (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
  exact moment_omitted_residual_nonpos_of_rational_powers z (fun j => (p.omittedBeta j : ℝ))
    (fun j => minimumMagnitude (ranges j)) (fun j => maximumMagnitude (ranges j))
    (fun j => lower j) (fun j => upper j) hq hq'
    (fun j => (magnitude_contains (hcontains j)).1)
    (fun j => by exact_mod_cast (powers j).1)
    (fun j => (magnitude_contains (hcontains j)).2.1)
    (fun j => (magnitude_contains (hcontains j)).2.2)
    (fun j => by exact_mod_cast (powers j).2.1)
    (fun j => by exact_mod_cast (powers j).2.2)
    (magnitude_contains hargs).2.2 (by exact_mod_cast valid.1)
    (by exact_mod_cast valid.2) hbudget.le

theorem adaptiveCornerCheck_omitted_rational {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {q : ℝ} (lower upper : Fin 3 → ℚ) (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hm : ps.Forall RayProfile.OmittedCoherent) (powers : rationalRayPowerBounds r main lower upper)
    (valid : ps.Forall (fun p => p.weights 3 = 0 ∨ rationalOmittedValid r main lower upper p)) :
    AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let z := rayPoint main x y
  refine ⟨z 0 + z 1 - z 2, List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  rcases List.forall_iff_forall_mem.mp valid p hp with zero | numeric
  · exact Or.inl zero
  · exact Or.inr (omitted_residual_nonpos_of_rational_box hq hq' powers numeric hx hy)

end HlawkaSchatten.Threshold

namespace HlawkaSchatten.Threshold

private def reflectRayInterval (r : RatInterval) : RatInterval := ⟨-r.hi, -r.lo⟩

private theorem reflectRayInterval_contains {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    (reflectRayInterval r).Contains (-x) := by
  unfold reflectRayInterval RatInterval.Contains
  push_cast
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private def pairedRayBox (r : Fin 3 → RatInterval) (omitted : Fin 3) : Fin 3 → RatInterval :=
  ![![r 1, reflectRayInterval (r 2), reflectRayInterval (r 0)],
    ![r 0, reflectRayInterval (r 2), reflectRayInterval (r 1)], ![r 0, r 1, r 2]] omitted

private theorem pairedRayBox_contains {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    (h : ∀ j, (r j).Contains (z j)) (omitted j : Fin 3) :
    (pairedRayBox r omitted j).Contains (pairedRayCoordinates omitted z j) := by
  fin_cases omitted <;> fin_cases j <;>
    first | exact h _ | exact reflectRayInterval_contains (h _)

private def orientedRayBox (r : Fin 3 → RatInterval) (omitted : Fin 3)
    (reverse : Bool) (j : Fin 3) : RatInterval :=
  if reverse then reflectRayInterval (pairedRayBox r omitted j) else pairedRayBox r omitted j

private def orientedRayCoordinates (z : Fin 3 → ℝ) (omitted : Fin 3)
    (reverse : Bool) (j : Fin 3) : ℝ :=
  if reverse then -(pairedRayCoordinates omitted z j) else pairedRayCoordinates omitted z j

private theorem orientedRayBox_contains {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    (h : ∀ j, (r j).Contains (z j)) (omitted : Fin 3) (reverse : Bool) (j : Fin 3) :
    (orientedRayBox r omitted reverse j).Contains (orientedRayCoordinates z omitted reverse j) := by
  cases reverse
  · exact pairedRayBox_contains h omitted j
  · exact reflectRayInterval_contains (pairedRayBox_contains h omitted j)

private def rayIntervalEndpoint (r : RatInterval) (i : Fin 2) : ℚ := ![r.lo, r.hi] i

private def rationalPairedCorners (r : Fin 3 → RatInterval) (α β γ η : ℚ) : Prop :=
  ∀ i j k : Fin 2, let a := rayIntervalEndpoint (r 0) i
                  let b := rayIntervalEndpoint (r 1) j
                  let c := rayIntervalEndpoint (r 2) k
                  0 ≤ α * (c-b) * (a-c) + β*a + γ*b + η*c

private instance (r : Fin 3 → RatInterval) (α β γ η : ℚ) :
    Decidable (rationalPairedCorners r α β γ η) := by
  unfold rationalPairedCorners
  infer_instance

private theorem rationalPairedCorners_nonneg {r : Fin 3 → RatInterval} {z : Fin 3 → ℝ}
    {α β γ η : ℚ} (hα : 0 ≤ α) (contains : ∀ j, (r j).Contains (z j))
    (proof : rationalPairedCorners r α β γ η) :
    0 ≤ pairedQuadratic (α : ℝ) (β : ℝ) (γ : ℝ) (η : ℝ) 0 (z 0) (z 1) (z 2) := by
  refine pairedQuadratic_nonneg_of_corners (by exact_mod_cast hα) (contains 0) (contains 1) (contains 2) ?_
  intro a b c ha hb hc
  rcases ha with h | h <;> rcases hb with i | i <;> rcases hc with j | j <;>
    rw [h, i, j] <;> simp only [pairedQuadratic, add_zero]
  all_goals first
    | exact_mod_cast proof 0 0 0
    | exact_mod_cast proof 0 0 1
    | exact_mod_cast proof 0 1 0
    | exact_mod_cast proof 0 1 1
    | exact_mod_cast proof 1 0 0
    | exact_mod_cast proof 1 0 1
    | exact_mod_cast proof 1 1 0
    | exact_mod_cast proof 1 1 1

private def pairedTransfer (p : RayProfile) (omitted : Fin 3) : ℚ :=
  1 + p.omittedBeta (pairedRayIndex omitted 2)

private def pairedBlend (p : RayProfile) (omitted : Fin 3) : ℚ :=
  (1 - p.omittedBeta (pairedRayIndex omitted 0)) / pairedTransfer p omitted

private def quadraticOmittedValid (r : RayRectangle) (main : Fin 3) (p : RayProfile)
    (omitted : Fin 3) (reverse : Bool) : Prop :=
  let box := orientedRayBox (monotoneRayBounds r main) omitted reverse
  let C := pairedTransfer p omitted
  let t := pairedBlend p omitted
  let α := (2-C)*(29/100)
  0 < C ∧ C ≤ 1 ∧ (∑ j, p.omittedBeta j)=1 ∧
    (∀ j, maximumMagnitude (box j) ≤ 1) ∧
    (box 1).hi ≤ (box 2).lo ∧ (box 2).hi ≤ (box 0).lo ∧
    (0 < (box 0).hi + (box 1).hi → rationalPairedCorners box α (-C*t) (C*(t-1)) C) ∧
    ((box 0).lo + (box 1).lo < 0 → rationalPairedCorners box α (C*t) (C*(1-t)) (-C))

private instance (r : RayRectangle) (main : Fin 3) (p : RayProfile)
    (omitted : Fin 3) (reverse : Bool) : Decidable (quadraticOmittedValid r main p omitted reverse) := by
  unfold quadraticOmittedValid
  infer_instance

private theorem omitted_residual_nonpos_of_quadratic_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} {omitted : Fin 3} {reverse : Bool} (hq : 1 < q) (hq' : q ≤ 2)
    (hκ : 29 / 50 ≤ q-1) (valid : quadraticOmittedValid r main p omitted reverse)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2-z 0-z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  let box := orientedRayBox ranges omitted reverse
  let u := orientedRayCoordinates z omitted reverse
  let C := pairedTransfer p omitted
  let t := pairedBlend p omitted
  change moment q (z 2-z 0-z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have orig (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have contained (j : Fin 3) : (box j).Contains (u j) := orientedRayBox_contains orig omitted reverse j
  have hC : 0 < C := valid.1
  have hC₁ : C ≤ 1 := valid.2.1
  have hα : 0 ≤ (2-C)*(29/100) := by
    have hn : 0 ≤ 2-C := by linarith only [hC₁]
    positivity
  have hunit (j : Fin 3) : |u j| ≤ 1 :=
    (magnitude_contains (contained j)).2.2.trans (by exact_mod_cast valid.2.2.2.1 j)
  have hb : u 1 ≤ u 2 := (contained 1).2.trans
    ((show ((box 1).hi:ℝ) ≤ (box 2).lo by exact_mod_cast valid.2.2.2.2.1).trans (contained 2).1)
  have hc : u 2 ≤ u 0 := (contained 2).2.trans
    ((show ((box 2).hi:ℝ) ≤ (box 0).lo by exact_mod_cast valid.2.2.2.2.2.1).trans (contained 0).1)
  have first (h : 0 < u 0+u 1) :
      (C:ℝ)*((t:ℝ)*(u 0-u 1)-(u 2-u 1)) ≤ (2-(C:ℝ))*(29/50)/2*(u 2-u 1)*(u 0-u 2) := by
    have upper : 0 < (box 0).hi+(box 1).hi := by
      exact_mod_cast (show (0:ℝ) < ((box 0).hi:ℝ)+(box 1).hi by
        linarith only [h,(contained 0).2,(contained 1).2])
    have rule := rationalPairedCorners_nonneg hα contained (valid.2.2.2.2.2.2.1 upper)
    unfold pairedQuadratic at rule
    push_cast at rule
    nlinarith only [rule]
  have second (h : u 0+u 1 < 0) :
      (C:ℝ)*((u 2-u 1)-(t:ℝ)*(u 0-u 1)) ≤ (2-(C:ℝ))*(29/50)/2*(u 2-u 1)*(u 0-u 2) := by
    have lower : (box 0).lo+(box 1).lo < 0 := by
      exact_mod_cast (show ((box 0).lo:ℝ)+(box 1).lo < (0:ℝ) by
        linarith only [h,(contained 0).1,(contained 1).1])
    have rule := rationalPairedCorners_nonneg hα contained (valid.2.2.2.2.2.2.2 lower)
    unfold pairedQuadratic at rule
    push_cast at rule
    nlinarith only [rule]
  have done := pairedMomentResidual_nonpos_of_order hq hq'
    (show (0:ℝ) ≤ C by exact_mod_cast hC.le) (le_refl (C:ℝ))
    (show (C:ℝ) ≤ 1 by exact_mod_cast hC₁) (hunit 0) (hunit 1) hb hc
    (le_refl (t:ℝ)) (le_refl (t:ℝ)) (by norm_num) hκ first second
  have ht : C*t = 1-p.omittedBeta (pairedRayIndex omitted 0) := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hC.ne'
  have identity := omitted_residual_eq_paired (q:=q) (C:=(C:ℝ)) (t:=(t:ℝ))
    z (fun j => (p.omittedBeta j : ℝ)) omitted
    (by exact_mod_cast valid.2.2.1)
    (by exact_mod_cast (rfl : C=1+p.omittedBeta (pairedRayIndex omitted 2)))
    (by exact_mod_cast ht)
  rw [identity]
  cases reverse
  · exact done
  · simpa [u, orientedRayCoordinates, pairedMomentResidual_neg] using done

theorem adaptiveCornerCheck_omitted_mixed {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {q : ℝ} (lower upper : Fin 3 → ℚ) (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hm : ps.Forall RayProfile.OmittedCoherent) (powers : rationalRayPowerBounds r main lower upper)
    (valid : ps.Forall (fun p => p.weights 3 = 0 ∨ rationalOmittedValid r main lower upper p ∨
      ∃ omitted : Fin 3, ∃ reverse : Bool, quadraticOmittedValid r main p omitted reverse)) :
    AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let z := rayPoint main x y
  refine ⟨z 0 + z 1 - z 2, List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  rcases List.forall_iff_forall_mem.mp valid p hp with zero | numeric | ⟨omitted, reverse, quadratic⟩
  · exact Or.inl zero
  · exact Or.inr (omitted_residual_nonpos_of_rational_box hq hq' powers numeric hx hy)
  · exact Or.inr (omitted_residual_nonpos_of_quadratic_box (by linarith only [hq]) (by linarith only [hq'])
      (by linarith only [hq]) quadratic hx hy)

end HlawkaSchatten.Threshold






open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaLowerHigh16QuadraticMixedChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)]⟩,
  ⟨![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(3964786881/8388608000:ℚ), (612160819/1677721600:ℚ), (21297141/131072000:ℚ)]⟩,
  ⟨![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)],![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)],![(1984053293/4194304000:ℚ), (3163806569/8388608000:ℚ), (251338969/1677721600:ℚ)]⟩,
  ⟨![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)]⟩,
  ⟨![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)],![(203036449/419430400:ℚ), (122323079/335544320:ℚ), (253960409/1677721600:ℚ)]⟩,
  ⟨![(41/288:ℚ), (383/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (1149/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406541103/838860800:ℚ), (76662553/209715200:ℚ), (25133897/167772160:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (2344581/8388608:ℚ) (1325945506735,1325945506757) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (6044027/8388608:ℚ) (5947838721117,5947838721141) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (10733189/8388608:ℚ) (14779257146609,14779257146651) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (38045/65536:ℚ) (4223376939926,4223376939953) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (27491/65536:ℚ) (2523541554241,2523541554267) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (5277/65536:ℚ) (184460712545,184460712552) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (70813/65536:ℚ) (11305952168225,11305952168237) (by decide +kernel)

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

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-428027/2097152:ℚ), (2812809/16777216:ℚ), (-3200635/4194304:ℚ)]

private def mixed_000 : ℚ := (-2280039/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (3964751/8388608:ℚ) (3048849185483,3048849185511) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (229553/8388608:ℚ) (33343380175,33343380180) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (12353359/8388608:ℚ) (18468198289607,18468198289686) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (22696321/33554432:ℚ) (5381238011709,5381238011734) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (5919105/33554432:ℚ) (639352705267,639352705282) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (10858111/33554432:ℚ) (1672535426242,1672535426265) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (39473537/33554432:ℚ) (12936859271029,12936859271055) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(2861589/8388608:ℚ), (817287/4194304:ℚ), (-12673139/16777216:ℚ)]

private def mixed_0010 : ℚ := (655149/2097152:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw16,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (18892723/33554432:ℚ) (4023672726100,4023672726128) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (2115507/33554432:ℚ) (125173778844,125173778851) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (6273101/33554432:ℚ) (701008275721,701008275737) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (44058547/33554432:ℚ) (15398194698892,15398194698940) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (12737975/16777216:ℚ) (6462604403676,6462604403698) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (4039241/16777216:ℚ) (1046712195652,1046712195671) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (155063/16777216:ℚ) (5968300958,5968300961) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (16932279/16777216:ℚ) (10146885257256,10146885257260) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-901303/2097152:ℚ), (-578905/4194304:ℚ), (-3673911/4194304:ℚ)]

private def mixed_00110 : ℚ := (-2963191/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw48 := cornerPower qLo qHi (23868059/33554432:ℚ) (5828168200592,5828168200616) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (1297765/33554432:ℚ) (57697253763,57697253768) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (40645275/33554432:ℚ) (13550778757861,13550778757892) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (26720713/33554432:ℚ) (6970184561343,6970184561363) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1554889/33554432:ℚ) (76838695423,76838695428) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (6833719/33554432:ℚ) (802867480316,802867480332) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (35109321/33554432:ℚ) (10744352208098,10744352208106) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(1146297/2097152:ℚ), (21239/524288:ℚ), (-13967889/16777216:ℚ)]

private def mixed_001110 : ℚ := (29717/32768:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw46,pw56,pw57] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def pw58 := cornerPower qLo qHi (31889959/33554432:ℚ) (9225263472203,9225263472211) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (1664473/33554432:ℚ) (85597088891,85597088897) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw58,pw59,pw59,pw58]⟩

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_001111 : Fin 3 → ℚ := ![(-2219705/4194304:ℚ), (-487471/2097152:ℚ), (-15112743/16777216:ℚ)]

private def mixed_001111 : ℚ := (-3561355/1048576:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 2 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw43,pw61,pw62] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw63 := cornerPower qLo qHi (14301595/33554432:ℚ) (2588121756657,2588121756683) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (36030053/33554432:ℚ) (11194356423939,11194356423951) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (31078811/33554432:ℚ) (8856124977956,8856124977967) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw63,pw64,pw63,pw65]⟩

private def pw66 := cornerPower qLo qHi (6101657/8388608:ℚ) (6037976799251,6037976799275) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (6481255/8388608:ℚ) (6644088314555,6644088314576) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (1907353/8388608:ℚ) (956002188545,956002188563) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw66,pw67,pw68,pw66]⟩

private def gap5Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-428027/2097152:ℚ), (3456703/8388608:ℚ), (-3200635/4194304:ℚ)]

private def mixed_0100 : ℚ := (-4317/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt12 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw69,pw45,pw70] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def pw71 := cornerPower qLo qHi (19659607/33554432:ℚ) (4285596087044,4285596087071) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (47449257/33554432:ℚ) (17318265913195,17318265913262) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw71,pw72,pw71,pw71]⟩

private def pw73 := cornerPower qLo qHi (29193205/33554432:ℚ) (8019740316845,8019740316860) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (37915659/33554432:ℚ) (12137016059725,12137016059744) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (12415989/33554432:ℚ) (2068535619368,2068535619393) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw73,pw74,pw75,pw75]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-571965/2097152:ℚ), (2086733/4194304:ℚ), (-13519303/16777216:ℚ)]

private def mixed_0101 : ℚ := (571435/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 2 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw77,pw17,pw78] (by decide +kernel) (gx:=gap0Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw79 := cornerPower qLo qHi (5433637/8388608:ℚ) (5024319116447,5024319116474) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (5052123/8388608:ℚ) (4476781745829,4476781745857) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (1239333/8388608:ℚ) (482709285780,482709285793) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (7530789/8388608:ℚ) (8428405561742,8428405561755) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (6874505/8388608:ℚ) (7294279825144,7294279825162) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (3611255/8388608:ℚ) (2629380340843,2629380340869) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (583049/8388608:ℚ) (146095703335,146095703342) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw83,pw84,pw85,pw83]⟩

private def gap7Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-901303/2097152:ℚ), (300709/524288:ℚ), (-3673911/4194304:ℚ)]

private def mixed_011000 : ℚ := (116719/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt16 pt8 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw87,pw88,pw69] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw89 := cornerPower qLo qHi (14829677/16777216:ℚ) (8223651661651,8223651661665) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (10336147/16777216:ℚ) (4640719902245,4640719902272) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (2246765/16777216:ℚ) (413114637208,413114637220) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (10635373/16777216:ℚ) (4855449697218,4855449697244) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw89,pw90,pw91,pw92]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_011001 : Fin 3 → ℚ := ![(-1039957/2097152:ℚ), (635929/1048576:ℚ), (-1854211/2097152:ℚ)]

private def mixed_011001 : ℚ := (255373/524288:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt13 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw44,pw43,pw93] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw94 := cornerPower qLo qHi (14561573/16777216:ℚ) (7989257407728,7989257407743) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (2215643/16777216:ℚ) (404081617975,404081617987) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (118491/16777216:ℚ) (3896645794,3896645797) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (16658725/16777216:ℚ) (9888291675609,9888291675613) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (30453009/33554432:ℚ) (8575153155758,8575153155770) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (11490031/33554432:ℚ) (1829418125656,1829418125680) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1092881/33554432:ℚ) (43942038258,43942038263) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (26258705/33554432:ℚ) (6780139067091,6780139067111) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw103.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(-387511/524288:ℚ), (444581/524288:ℚ), (-7996563/8388608:ℚ)]

private def mixed_0110100 : ℚ := (692207/524288:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw45,pw104,pw105] (by decide +kernel) (gx:=gap9Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw106 := cornerPower qLo qHi (29654777/33554432:ℚ) (8221640331706,8221640331720) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (8093959/33554432:ℚ) (1049892337697,1049892337716) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (294649/33554432:ℚ) (5503157174,5503157177) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw106,pw107,pw108,pw106]⟩

private def pw109 := cornerPower qLo qHi (30634201/33554432:ℚ) (8656160460181,8656160460193) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (2920231/33554432:ℚ) (208647149836,208647149844) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (823079/33554432:ℚ) (28036359387,28036359391) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (32731353/33554432:ℚ) (9614012878372,9614012878378) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw102,pw3,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (7865949/8388608:ℚ) (9030630873840,9030630873849) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1571235/8388608:ℚ) (703106319154,703106319169) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1629/8388608:ℚ) (13091384,13091387) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (7341661/8388608:ℚ) (8095388353588,8095388353603) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw102,pw42,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw118.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw102.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw102 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw119 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw120 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_011010100 : Fin 3 → ℚ := ![(-462479/1048576:ℚ), (969593/2097152:ℚ), (-1921005/2097152:ℚ)]

private def mixed_011010100 : ℚ := (-74491/32768:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw43,pw119,pw120] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def pw121 := cornerPower qLo qHi (7789333/8388608:ℚ) (8891614883982,8891614883992) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (1123563/8388608:ℚ) (413219847817,413219847829) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (74987/8388608:ℚ) (5660842996,5660842999) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw102,pw102,![pw121,pw122,pw123,pw121]⟩

private def pw124 := cornerPower qLo qHi (32807609/33554432:ℚ) (9649537502387,9649537502393) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (2843975/33554432:ℚ) (200077829256,200077829264) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (746823/33554432:ℚ) (24032470644,24032470648) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (30710457/33554432:ℚ) (8690336970862,8690336970873) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw102,![pw124,pw125,pw126,pw127]⟩

private def gap12Cap : ℚ := 4*(pw117.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw117 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw117.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw117 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010 : Fin 3 → ℚ := ![(-103591/524288:ℚ), (65463/524288:ℚ), (-15112743/16777216:ℚ)]

private def mixed_0110101010 : ℚ := (-394519/65536:ℚ)

private def form_0110101010 : CornerBilinear := cornerBilinearOf 2 shift_0110101010 mixed_0110101010

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010) (cross:=mixed_0110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010) (ps:=profiles) box_0110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt11 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw88,pw118,pw120] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def pw128 := cornerPower qLo qHi (33309363/33554432:ℚ) (9884487810442,9884487810445) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (4439373/33554432:ℚ) (405251056622,405251056634) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (245069/33554432:ℚ) (4109496525,4109496529) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (29115059/33554432:ℚ) (7985741485286,7985741485301) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw128,pw129,pw130,pw131]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw118.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101011 : Fin 3 → ℚ := ![(-406411/1048576:ℚ), (273411/524288:ℚ), (-15528639/16777216:ℚ)]

private def mixed_0110101011 : ℚ := (-97645/32768:ℚ)

private def form_0110101011 : CornerBilinear := cornerBilinearOf 2 shift_0110101011 mixed_0110101011

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101011) (cross:=mixed_0110101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101011) (ps:=profiles) box_0110101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw46,pw119,pw78] (by decide +kernel) (gx:=gap12Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw132 := cornerPower qLo qHi (8007423/8388608:ℚ) (9289413770356,9289413770364) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2478337/8388608:ℚ) (1447823217342,1447823217364) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (143103/8388608:ℚ) (15765983170,15765983173) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (6434559/8388608:ℚ) (6568377502363,6568377502385) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw102,pw15,![pw132,pw133,pw134,pw135]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw103.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010110 : Fin 3 → ℚ := ![(-992779/1048576:ℚ), (220449/262144:ℚ), (-16162039/16777216:ℚ)]

private def mixed_011010110 : ℚ := (14521/8192:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt23 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw56,pw118,pw93] (by decide +kernel) (gx:=gap10Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011010111) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def pw136 := cornerPower qLo qHi (16214537/16777216:ℚ) (9473669625464,9473669625471) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (8951287/16777216:ℚ) (3694602202742,3694602202770) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1534473/16777216:ℚ) (225737302374,225737302383) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (9923081/16777216:ℚ) (4350230588137,4350230588164) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw136,pw137,pw138,pw139]⟩

private def shift_0110110 : Fin 3 → ℚ := ![(-521553/1048576:ℚ), (600877/1048576:ℚ), (-7419993/8388608:ℚ)]

private def mixed_0110110 : ℚ := (185269/524288:ℚ)

private def form_0110110 : CornerBilinear := cornerBilinearOf 2 shift_0110110 mixed_0110110

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110110) (cross:=mixed_0110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110110) (ps:=profiles) box_0110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt20 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw87,pw88,pw86] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110111) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def box_011100 : RayRectangle := box_01110.half true false

private def pw140 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (26790093/33554432:ℚ) (6998890985172,6998890985192) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (31930163/33554432:ℚ) (9243703991849,9243703991856) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (10012877/33554432:ℚ) (1470929787529,1470929787551) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (18401485/33554432:ℚ) (3859117548627,3859117548655) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw7,pw140,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (3991007/4194304:ℚ) (9242737228807,9242737228815) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (3349025/4194304:ℚ) (6999763451199,6999763451218) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (845279/4194304:ℚ) (789596589885,789596589902) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (1893855/4194304:ℚ) (2835904221597,2835904221624) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw15,pw140,![pw145,pw146,pw147,pw148]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_011100 : Fin 3 → ℚ := ![(-321987/1048576:ℚ), (2040365/4194304:ℚ), (-6913493/8388608:ℚ)]

private def mixed_011100 : ℚ := (114763/1048576:ℚ)

private def form_011100 : CornerBilinear := cornerBilinearOf 2 shift_011100 mixed_011100

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100) (cross:=mixed_011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100) (ps:=profiles) box_011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt29 pt18 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw60,pw149,pw18] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011101) (main:=2) ![(14263/131072:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01111) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw150 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw150,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (26668897/33554432:ℚ) (6948773773124,6948773773145) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (9891681/33554432:ℚ) (1442810939230,1442810939252) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (15274143/33554432:ℚ) (2872571515088,2872571515116) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (35057505/33554432:ℚ) (10719230270289,10719230270297) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(87243/1048576:ℚ), (817287/4194304:ℚ), (-12673139/16777216:ℚ)]

private def mixed_10000 : ℚ := (31811/524288:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw87,pw157,pw47] (by decide +kernel) (gx:=gap7Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw158 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw158,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (7783939/8388608:ℚ) (8881857748662,8881857748672) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (3589635/8388608:ℚ) (2604474100684,2604474100710) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (4798973/8388608:ℚ) (4126488784089,4126488784117) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw161,pw162,pw163,pw161]⟩

private def pw164 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-156899/1048576:ℚ), (2116859/8388608:ℚ), (-11696571/16777216:ℚ)]

private def mixed_10001 : ℚ := (-355041/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw18,pw44,pw164] (by decide +kernel) (gx:=gap8Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw165 := cornerPower qLo qHi (30684963/33554432:ℚ) (8678905507241,8678905507252) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (5519139/33554432:ℚ) (572244830186,572244830200) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (11258077/33554432:ℚ) (1771230114545,1771230114568) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw165,pw166,pw167,pw165]⟩

private def pw168 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw169 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(59595/1048576:ℚ), (21239/524288:ℚ), (-13967889/16777216:ℚ)]

private def mixed_100100 : ℚ := (4163/524288:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt32 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw149,pw168,pw169] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw170 := cornerPower qLo qHi (29378351/33554432:ℚ) (8100503977527,8100503977541) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (18223/33554432:ℚ) (66817674,66817677) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (4176081/33554432:ℚ) (367823172766,367823172777) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (33572655/33554432:ℚ) (10008609103896,10008609103899) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (28488191/33554432:ℚ) (7714946348616,7714946348633) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (3322367/33554432:ℚ) (255987368211,255987368220) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (9260545/33554432:ℚ) (1299649710233,1299649710254) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (32682495/33554432:ℚ) (9591277314441,9591277314447) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (15448905/16777216:ℚ) (8774515931349,8774515931359) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (768841/16777216:ℚ) (75495328628,75495328634) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (3425463/16777216:ℚ) (806073974896,806073974912) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw178,pw179,pw180,pw178]⟩

private def pw181 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(51607/131072:ℚ), (-280243/1048576:ℚ), (-15258773/16777216:ℚ)]

private def mixed_10010100 : ℚ := (248019/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw103,pw19,pw181] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw182 := cornerPower qLo qHi (30892785/33554432:ℚ) (8772254258069,8772254258080) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (564495/33554432:ℚ) (15421769461,15421769465) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (2661647/33554432:ℚ) (180132122990,180132122998) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (32989937/33554432:ℚ) (9734672689095,9734672689100) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw102,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (14959993/16777216:ℚ) (8338483728527,8338483728541) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (279929/16777216:ℚ) (15221467904,15221467907) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (2865799/16777216:ℚ) (607550274807,607550274822) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (16008569/16777216:ℚ) (9283643623467,9283643623475) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw102,pw42,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (15728609/16777216:ℚ) (9027638655529,9027638655539) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (31/16777216:ℚ) (8180,8183) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (2097183/16777216:ℚ) (370379047754,370379047765) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw102,pw102,![pw190,pw191,pw192,pw190]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(461345/1048576:ℚ), (-232929/524288:ℚ), (-15630003/16777216:ℚ)]

private def mixed_1001010100 : ℚ := (-11399/32768:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw119,pw46,pw105] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw193 := cornerPower qLo qHi (31259221/33554432:ℚ) (8937744694542,8937744694552) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (198059/33554432:ℚ) (2932171838,2932171841) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (3343787/33554432:ℚ) (258608125694,258608125703) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (32307797/33554432:ℚ) (9417577023940,9417577023947) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw117,pw102,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (32435599/33554432:ℚ) (9476691029131,9476691029138) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (1118833/33554432:ℚ) (45607341396,45607341401) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (2167409/33554432:ℚ) (130076044389,130076044395) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (31387023/33554432:ℚ) (8995730962843,8995730962853) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw117,pw3,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap17Cap : ℚ := 4*(pw201.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw201 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010 : Fin 3 → ℚ := ![(-2669/65536:ℚ), (25701/524288:ℚ), (-15112743/16777216:ℚ)]

private def mixed_10010101010 : ℚ := (-44801/8192:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt11 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw118,pw103,pw120] (by decide +kernel) (gx:=gap17Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pw202 := cornerPower qLo qHi (33055441/33554432:ℚ) (9765326096079,9765326096083) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (498991/33554432:ℚ) (12683289546,12683289549) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (2596143/33554432:ℚ) (173156559023,173156559031) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (30958289/33554432:ℚ) (8801753451003,8801753451013) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw102,pw3,![pw202,pw203,pw204,pw205]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw119.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011 : Fin 3 → ℚ := ![(-47777/262144:ℚ), (294043/1048576:ℚ), (-15038541/16777216:ℚ)]

private def mixed_10010101011 : ℚ := (-421845/32768:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 2 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt41 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw88,pw60] (by decide +kernel) (gx:=gap18Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw206 := cornerPower qLo qHi (32099269/33554432:ℚ) (9321417161027,9321417161035) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (641989/33554432:ℚ) (18909588540,18909588544) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (5649467/33554432:ℚ) (593809698228,593809698242) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (30002117/33554432:ℚ) (8374791551611,8374791551624) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw42,pw102,![pw206,pw207,pw208,pw209]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(371149/524288:ℚ), (-824429/1048576:ℚ), (-3977739/4194304:ℚ)]

private def mixed_1001010110 : ℚ := (335773/65536:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt38 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw118,pw61,pw60] (by decide +kernel) (gx:=gap14Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def pw210 := cornerPower qLo qHi (4034443/4194304:ℚ) (9402680185767,9402680185774) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (28789/4194304:ℚ) (3724254121,3724254125) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (422005/4194304:ℚ) (262572864113,262572864123) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (3903371/4194304:ℚ) (8923132757162,8923132757172) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw102,pw117,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (32775771/33554432:ℚ) (9634699570099,9634699570105) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (269915/33554432:ℚ) (4789164912,4789164915) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (4972965/33554432:ℚ) (485124185921,485124185934) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (29630043/33554432:ℚ) (8210774294472,8210774294486) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw42,pw117,![pw214,pw215,pw216,pw217]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw119.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101110 : Fin 3 → ℚ := ![(690173/1048576:ℚ), (-217931/262144:ℚ), (-15958251/16777216:ℚ)]

private def mixed_10010101110 : ℚ := (277/64:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt46 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw46,pw78] (by decide +kernel) (gx:=gap14Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def pw218 := cornerPower qLo qHi (32607523/33554432:ℚ) (9556428520067,9556428520073) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (422621/33554432:ℚ) (9747429753,9747429756) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (3044061/33554432:ℚ) (222843036985,222843036994) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (31034659/33554432:ℚ) (8836192183605,8836192183615) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw102,pw201,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (16574887/16777216:ℚ) (9809532850842,9809532850846) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (59815/16777216:ℚ) (1318726638,1318726641) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (2299481/16777216:ℚ) (428582667491,428582667503) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (14739879/16777216:ℚ) (8144865819803,8144865819817) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw42,pw201,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw227 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw227.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw227 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011110 : Fin 3 → ℚ := ![(464301/1048576:ℚ), (-27811/262144:ℚ), (-15578011/16777216:ℚ)]

private def mixed_100101011110 : ℚ := (-5253/2048:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 2 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw88,pw78] (by decide +kernel) (gx:=gap14Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def pw228 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (16504355/16777216:ℚ) (9743454110329,9743454110334) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (10717/16777216:ℚ) (86418122,86418125) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (1845725/16777216:ℚ) (302502937699,302502937709) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (15193635/16777216:ℚ) (8545832114700,8545832114712) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw228,pw201,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (33412455/33554432:ℚ) (9933019408028,9933019408031) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (141977/33554432:ℚ) (1729979471,1729979474) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3287705/33554432:ℚ) (251767349588,251767349597) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (30266727/33554432:ℚ) (8492163646107,8492163646119) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw228,pw3,![pw233,pw234,pw235,pw236]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw118.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw226.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw226 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111110 : Fin 3 → ℚ := ![(83637/262144:ℚ), (-34265/32768:ℚ), (-15564197/16777216:ℚ)]

private def mixed_1001010111110 : ℚ := (44173/8192:ℚ)

private def form_1001010111110 : CornerBilinear := cornerBilinearOf 2 shift_1001010111110 mixed_1001010111110

private theorem check_1001010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111110) (cross:=mixed_1001010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111110) (ps:=profiles) box_1001010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt44 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw103,pw78] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private def box_10010101111110 : RayRectangle := box_1001010111111.half true false

private def pw237 := cornerPower qLo qHi (16609739/16777216:ℚ) (9842245173255,9842245173259) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (36405/16777216:ℚ) (600287205,600287208) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (1740341/16777216:ℚ) (275588642052,275588642062) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (15167947/16777216:ℚ) (8522943100448,8522943100460) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw228,pw226,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (33351627/33554432:ℚ) (9904373403361,9904373403365) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (59339/33554432:ℚ) (434044130,434044133) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (4397109/33554432:ℚ) (399153167449,399153167460) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (29419467/33554432:ℚ) (8118479940938,8118479940953) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw42,pw226,![pw241,pw242,pw243,pw244]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw104.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw245 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw246 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw246.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw246 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111110 : Fin 3 → ℚ := ![(200527/262144:ℚ), (-106441/131072:ℚ), (-254427/262144:ℚ)]

private def mixed_10010101111110 : ℚ := (8915/4096:ℚ)

private def form_10010101111110 : CornerBilinear := cornerBilinearOf 2 shift_10010101111110 mixed_10010101111110

private theorem check_10010101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111110) (cross:=mixed_10010101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111110) (ps:=profiles) box_10010101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw88,pw93] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10010101111111 : RayRectangle := box_1001010111111.half true true

private theorem check_10010101111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111111 :=
  adaptiveCornerCheck_omitted (r:=box_10010101111111) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8380708006932,8380708006945),
    (9248618931175,9248618931191),
    (9487949407744,9487949407756)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_split box_1001010111111 true check_10010101111110 check_10010101111111

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 false check_1001010111110 check_1001010111111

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

private def pw247 := cornerPower qLo qHi (32656549/33554432:ℚ) (9579211690478,9579211690483) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (3296421/33554432:ℚ) (252826065095,252826065105) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (9286491/33554432:ℚ) (1305425811252,1305425811273) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (28462245/33554432:ℚ) (7703812591954,7703812591970) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw247,pw248,pw249,pw250]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(388223/1048576:ℚ), (-187625/524288:ℚ), (-15209507/16777216:ℚ)]

private def mixed_10010110 : ℚ := (438033/262144:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 2 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt35 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw46,pw56,pw120] (by decide +kernel) (gx:=gap15Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def pw251 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (3969729/4194304:ℚ) (9164756074122,9164756074131) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (299713/4194304:ℚ) (152653008988,152653008996) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (1011007/4194304:ℚ) (1048678996671,1048678996689) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (3707585/4194304:ℚ) (8224234396798,8224234396812) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw251,pw42,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (32869235/33554432:ℚ) (9678281909968,9678281909973) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (1411955/33554432:ℚ) (65948371294,65948371299) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (6976653/33554432:ℚ) (829645744550,829645744567) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (28674931/33554432:ℚ) (7795253730954,7795253730970) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw251,pw102,![pw256,pw257,pw258,pw259]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw103.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011100 : Fin 3 → ℚ := ![(184333/524288:ℚ), (-332995/1048576:ℚ), (-3790923/4194304:ℚ)]

private def mixed_1001011100 : ℚ := (11257/8192:ℚ)

private def form_1001011100 : CornerBilinear := cornerBilinearOf 2 shift_1001011100 mixed_1001011100

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011100) (cross:=mixed_1001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011100) (ps:=profiles) box_1001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt45 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw104,pw43,pw78] (by decide +kernel) (gx:=gap25Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001011101 : RayRectangle := box_100101110.half false true

private def box_10010111010 : RayRectangle := box_1001011101.half true false

private def pw260 := cornerPower qLo qHi (1009457/1048576:ℚ) (9415187161157,9415187161164) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (59185/1048576:ℚ) (105039203392,105039203398) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (235727/1048576:ℚ) (938949490960,938949490978) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (911153/1048576:ℚ) (8003936799122,8003936799137) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw251,pw228,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (33177443/33554432:ℚ) (9822513194943,9822513194947) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (2768739/33554432:ℚ) (191753831211,191753831219) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (8765597/33554432:ℚ) (1191288529725,1191288529745) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (27934563/33554432:ℚ) (7478668613487,7478668613504) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw15,pw228,![pw264,pw265,pw266,pw267]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw46.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw104.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111010 : Fin 3 → ℚ := ![(245451/1048576:ℚ), (-46099/262144:ℚ), (-14750409/16777216:ℚ)]

private def mixed_10010111010 : ℚ := (11949/16384:ℚ)

private def form_10010111010 : CornerBilinear := cornerBilinearOf 2 shift_10010111010 mixed_10010111010

private theorem check_10010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111010) (cross:=mixed_10010111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111010) (ps:=profiles) box_10010111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt54 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw103,pw19,pw93] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_10010111011 : RayRectangle := box_1001011101.half true true

private theorem check_10010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111011 :=
  adaptiveCornerCheck_omitted (r:=box_10010111011) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_split box_1001011101 true check_10010111010 check_10010111011

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def box_10010111100 : RayRectangle := box_1001011110.half false false

private def box_100101111000 : RayRectangle := box_10010111100.half false false

private def pw268 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (32471593/33554432:ℚ) (9493364453982,9493364453988) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (1014313/33554432:ℚ) (39041456535,39041456539) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (6325719/33554432:ℚ) (710350646768,710350646784) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (29325865/33554432:ℚ) (8077578412768,8077578412782) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw268,pw102,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (16549423/16777216:ℚ) (9785657589398,9785657589402) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (296495/16777216:ℚ) (16673709386,16673709390) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (2849233/16777216:ℚ) (601993309760,601993309775) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (14452271/16777216:ℚ) (7894417806311,7894417806327) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw268,pw117,![pw273,pw274,pw275,pw276]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw103.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101111000 : Fin 3 → ℚ := ![(125231/262144:ℚ), (-174605/262144:ℚ), (-15579753/16777216:ℚ)]

private def mixed_100101111000 : ℚ := (49249/16384:ℚ)

private def form_100101111000 : CornerBilinear := cornerBilinearOf 2 shift_100101111000 mixed_100101111000

private theorem check_100101111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111000) (cross:=mixed_100101111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111000) (ps:=profiles) box_100101111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw61,pw93] (by decide +kernel) (gx:=gap28Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100101111001 : RayRectangle := box_10010111100.half false true

private theorem check_100101111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111001 :=
  adaptiveCornerCheck_omitted (r:=box_100101111001) (main:=2) ![⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (9053944576526,9053944576545),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111100 :=
  adaptiveCornerCheck_split box_10010111100 false check_100101111000 check_100101111001

private def box_10010111101 : RayRectangle := box_1001011110.half false true

private theorem check_10010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010111101) (main:=2) ![(72011/1048576:ℚ), (1/256:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw277 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (28919557/33554432:ℚ) (7900918569083,7900918569098) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (12142341/33554432:ℚ) (1996743685882,1996743685906) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (17217787/33554432:ℚ) (3473132544588,3473132544616) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (33113861/33554432:ℚ) (9792694452570,9792694452574) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw277,pw7,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (4079029/4194304:ℚ) (9567908686937,9567908686943) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (933301/4194304:ℚ) (923831930096,923831930114) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (1688139/4194304:ℚ) (2363419829161,2363419829187) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (3554741/4194304:ℚ) (7693383247935,7693383247952) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw277,pw15,![pw282,pw283,pw284,pw285]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw286 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_1001100 : Fin 3 → ℚ := ![(226637/1048576:ℚ), (-837/8192:ℚ), (-14636057/16777216:ℚ)]

private def mixed_1001100 : ℚ := (303391/524288:ℚ)

private def form_1001100 : CornerBilinear := cornerBilinearOf 2 shift_1001100 mixed_1001100

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100) (cross:=mixed_1001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100) (ps:=profiles) box_1001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt35 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw286,pw32,pw181] (by decide +kernel) (gx:=gap29Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw287 := cornerPower qLo qHi (1927105/2097152:ℚ) (8745668184293,8745668184304) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (616385/2097152:ℚ) (1435992107596,1435992107618) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (956479/2097152:ℚ) (2881376110855,2881376110882) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw277,pw277,![pw287,pw288,pw289,pw287]⟩

private def pw290 := cornerPower qLo qHi (16421289/16777216:ℚ) (9665844329728,9665844329733) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (5935529/16777216:ℚ) (1926500319447,1926500319471) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (8744535/16777216:ℚ) (3560264618799,3560264618826) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (14324137/16777216:ℚ) (7783771136608,7783771136624) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw7,pw277,![pw290,pw291,pw292,pw293]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw286.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw286 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw286.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw286 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010 : Fin 3 → ℚ := ![(710157/2097152:ℚ), (-219437/1048576:ℚ), (-1954731/2097152:ℚ)]

private def mixed_10011010 : ℚ := (207301/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt34 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw45,pw17,pw120] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def box_1001101100 : RayRectangle := box_100110110.half true false

private def pw294 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (31723155/33554432:ℚ) (9148900140048,9148900140056) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (8654483/33554432:ℚ) (1167442985853,1167442985873) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (14414189/33554432:ℚ) (2620490978929,2620490978956) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (29626003/33554432:ℚ) (8208999962538,8208999962552) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw277,pw294,![pw295,pw296,pw297,pw298]⟩

private def pw299 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (31836647/33554432:ℚ) (9200831623359,9200831623367) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (10865127/33554432:ℚ) (1674248640505,1674248640528) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (16397849/33554432:ℚ) (3214661818976,3214661819004) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (29739495/33554432:ℚ) (8258898464226,8258898464240) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw299,pw277,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower qLo qHi (16358995/16777216:ℚ) (9607792571126,9607792571132) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (4824659/16777216:ℚ) (1387183325340,1387183325361) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (7758253/16777216:ℚ) (2945149650747,2945149650774) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (14261843/16777216:ℚ) (7730187311964,7730187311981) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw299,pw294,![pw304,pw305,pw306,pw307]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw286.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw286 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw149.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw149 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101100 : Fin 3 → ℚ := ![(94401/1048576:ℚ), (110309/1048576:ℚ), (-1708533/2097152:ℚ)]

private def mixed_1001101100 : ℚ := (2033/16384:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw56,pw16,pw78] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half true true

private def box_10011011010 : RayRectangle := box_1001101101.half false false

private def pw308 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (32220019/33554432:ℚ) (9377055000010,9377055000017) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (9151347/33554432:ℚ) (1275443847311,1275443847332) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (14965901/33554432:ℚ) (2781234555455,2781234555482) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (29074291/33554432:ℚ) (7968025796714,7968025796729) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw308,pw294,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (8280955/8388608:ℚ) (9797362822956,9797362822960) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (1989499/8388608:ℚ) (1022077310983,1022077311002) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (3515525/8388608:ℚ) (2519765490643,2519765490669) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (6970235/8388608:ℚ) (7455927666748,7455927666765) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw308,pw15,![pw313,pw314,pw315,pw316]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw286.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw286 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011011010 : Fin 3 → ℚ := ![(13451/131072:ℚ), (76187/1048576:ℚ), (-3461379/4194304:ℚ)]

private def mixed_10011011010 : ℚ := (1319/8192:ℚ)

private def form_10011011010 : CornerBilinear := cornerBilinearOf 2 shift_10011011010 mixed_10011011010

private theorem check_10011011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011011010) (cross:=mixed_10011011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011011010) (ps:=profiles) box_10011011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt62 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw19,pw168,pw93] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_10011011011 : RayRectangle := box_1001101101.half false true

private def box_100110110110 : RayRectangle := box_10011011011.half true false

private def pw317 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (32669447/33554432:ℚ) (9585208924688,9585208924693) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (8552199/33554432:ℚ) (1145650090363,1145650090383) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (14516473/33554432:ℚ) (2650024736123,2650024736150) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (28475143/33554432:ℚ) (7709346545068,7709346545084) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw308,pw317,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower qLo qHi (8291279/8388608:ℚ) (9816729453145,9816729453150) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (2261967/8388608:ℚ) (1252661074664,1252661074684) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (3767345/8388608:ℚ) (2811775503724,2811775503751) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (6980559/8388608:ℚ) (7473438600883,7473438600901) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw299,pw317,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (13/32:ℚ) (7/16:ℚ) pw326.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((13/32:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw326 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw19.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110110110 : Fin 3 → ℚ := ![(49337/524288:ℚ), (22467/262144:ℚ), (-430085/524288:ℚ)]

private def mixed_100110110110 : ℚ := (1151/8192:ℚ)

private def form_100110110110 : CornerBilinear := cornerBilinearOf 2 shift_100110110110 mixed_100110110110

private theorem check_100110110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110110110) (cross:=mixed_100110110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110110110) (ps:=profiles) box_100110110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt70 pt67 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw149,pw168,pw76] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_100110110111 : RayRectangle := box_10011011011.half true true

private theorem check_100110110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110110111) (main:=2) ![(62031/262144:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(283237/1048576:ℚ), (17589/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011011 :=
  adaptiveCornerCheck_split box_10011011011 true check_100110110110 check_100110110111

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_split box_1001101101 false check_10011011010 check_10011011011

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 true check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half false true

private def box_1001101110 : RayRectangle := box_100110111.half true false

private def box_10011011100 : RayRectangle := box_1001101110.half false false

private def pw327 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (16169637/16777216:ℚ) (9432123837856,9432123837862) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (5683877/16777216:ℚ) (1798657182156,1798657182179) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (8471899/16777216:ℚ) (3385942761663,3385942761690) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (14596773/16777216:ℚ) (8019888791861,8019888791876) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw327,pw277,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (8304241/8388608:ℚ) (9841064645976,9841064645980) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (2537073/8388608:ℚ) (1502583898613,1502583898636) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (4016527/8388608:ℚ) (3112195329466,3112195329494) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (6993521/8388608:ℚ) (7495445407047,7495445407064) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw327,pw294,![pw332,pw333,pw334,pw335]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw45.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011011100 : Fin 3 → ℚ := ![(43579/524288:ℚ), (116091/1048576:ℚ), (-13617563/16777216:ℚ)]

private def mixed_10011011100 : ℚ := (3653/32768:ℚ)

private def form_10011011100 : CornerBilinear := cornerBilinearOf 2 shift_10011011100 mixed_10011011100

private theorem check_10011011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011011100) (cross:=mixed_10011011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011011100) (ps:=profiles) box_10011011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw56,pw32,pw93] (by decide +kernel) (gx:=gap38Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_10011011101 : RayRectangle := box_1001101110.half false true

private def box_100110111010 : RayRectangle := box_10011011101.half true false

private def pw336 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (32776147/33554432:ℚ) (9634874753742,9634874753748) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (10756051/33554432:ℚ) (1647687024811,1647687024834) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (16506925/33554432:ℚ) (3248619650281,3248619650309) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (28581843/33554432:ℚ) (7755182948159,7755182948175) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw327,pw336,![pw337,pw338,pw339,pw340]⟩

private def pw341 := cornerPower qLo qHi (33277831/33554432:ℚ) (9869661329809,9869661329813) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (11257735/33554432:ℚ) (1771144833598,1771144833622) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (17053817/33554432:ℚ) (3420855088437,3420855088465) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (28034951/33554432:ℚ) (7521310775493,7521310775510) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw7,pw336,![pw341,pw342,pw343,pw344]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (15/32:ℚ) (1/2:ℚ) pw168.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((15/32:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw168 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw56.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110111010 : Fin 3 → ℚ := ![(5053/65536:ℚ), (63115/524288:ℚ), (-6773287/8388608:ℚ)]

private def mixed_100110111010 : ℚ := (405/4096:ℚ)

private def form_100110111010 : CornerBilinear := cornerBilinearOf 2 shift_100110111010 mixed_100110111010

private theorem check_100110111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110111010) (cross:=mixed_100110111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110111010) (ps:=profiles) box_100110111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt64 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw286,pw32,pw76] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_100110111011 : RayRectangle := box_10011011101.half true true

private theorem check_100110111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110111011) (main:=2) ![(311965/1048576:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (193339/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011101 :=
  adaptiveCornerCheck_split box_10011011101 true check_100110111010 check_100110111011

private theorem check_1001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101110 :=
  adaptiveCornerCheck_split box_1001101110 false check_10011011100 check_10011011101

private def box_1001101111 : RayRectangle := box_100110111.half true true

private theorem check_1001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001101111) (main:=2) ![(4365/16384:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (166257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_100111000 : RayRectangle := box_10011100.half false false

private def box_1001110000 : RayRectangle := box_100111000.half true false

private def pw345 := cornerPower qLo qHi (31651343/33554432:ℚ) (9116096593544,9116096593553) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (4388367/33554432:ℚ) (397896126395,397896126406) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (10291697/33554432:ℚ) (1536376127669,1536376127691) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (29554191/33554432:ℚ) (8177484397732,8177484397746) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw15,pw251,![pw345,pw346,pw347,pw348]⟩

private def pw349 := cornerPower qLo qHi (31654317/33554432:ℚ) (9117454246178,9117454246187) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (6488493/33554432:ℚ) (739539148020,739539148036) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (12385875/33554432:ℚ) (2060589394973,2060589394998) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (29557165/33554432:ℚ) (8178788685394,8178788685408) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw294,pw15,![pw349,pw350,pw351,pw352]⟩

private def pw353 := cornerPower qLo qHi (32601569/33554432:ℚ) (9553662964219,9553662964224) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (5338593/33554432:ℚ) (542860017606,542860017619) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (11438623/33554432:ℚ) (1816462081082,1816462081106) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (28407265/33554432:ℚ) (7680239596054,7680239596071) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw294,pw251,![pw353,pw354,pw355,pw356]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw43.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw46.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110000 : Fin 3 → ℚ := ![(77867/524288:ℚ), (1421/262144:ℚ), (-14201899/16777216:ℚ)]

private def mixed_1001110000 : ℚ := (2391/8192:ℚ)

private def form_1001110000 : CornerBilinear := cornerBilinearOf 2 shift_1001110000 mixed_1001110000

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110000) (cross:=mixed_1001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110000) (ps:=profiles) box_1001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw61,pw286,pw78] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_1001110001 : RayRectangle := box_100111000.half true true

private def box_10011100010 : RayRectangle := box_1001110001.half false false

private def pw357 := cornerPower qLo qHi (16062353/16777216:ℚ) (9333127576941,9333127576949) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (2430865/16777216:ℚ) (468038261691,468038261704) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (5433455/16777216:ℚ) (1674684128639,1674684128663) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (14489489/16777216:ℚ) (7926664330429,7926664330445) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw317,pw251,![pw357,pw358,pw359,pw360]⟩

private def pw361 := cornerPower qLo qHi (33115989/33554432:ℚ) (9793691902629,9793691902634) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (3755861/33554432:ℚ) (310911410013,310911410023) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (9875627/33554432:ℚ) (1439101268843,1439101268864) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (27873109/33554432:ℚ) (7452608761838,7452608761855) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw317,pw42,![pw361,pw362,pw363,pw364]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw43.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw103.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100010 : Fin 3 → ℚ := ![(46347/262144:ℚ), (-34007/524288:ℚ), (-14436993/16777216:ℚ)]

private def mixed_10011100010 : ℚ := (13923/32768:ℚ)

private def form_10011100010 : CornerBilinear := cornerBilinearOf 2 shift_10011100010 mixed_10011100010

private theorem check_10011100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100010) (cross:=mixed_10011100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100010) (ps:=profiles) box_10011100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt54 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw88,pw56,pw93] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_10011100011 : RayRectangle := box_1001110001.half false true

private def box_100111000110 : RayRectangle := box_10011100011.half true false

private def pw365 := cornerPower qLo qHi (32615437/33554432:ℚ) (9560104927799,9560104927805) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (4303885/33554432:ℚ) (385823796931,385823796943) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (10376179/33554432:ℚ) (1556413188185,1556413188208) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (28421133/33554432:ℚ) (7686183067392,7686183067408) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw317,pw268,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (16543347/16777216:ℚ) (9779963854073,9779963854077) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (2387571/16777216:ℚ) (454895295987,454895295999) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (5476749/16777216:ℚ) (1695883030838,1695883030862) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (13921907/16777216:ℚ) (7440197902292,7440197902310) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw294,pw268,![pw369,pw370,pw371,pw372]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (9/32:ℚ) (5/16:ℚ) pw19.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((9/32:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw88.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111000110 : Fin 3 → ℚ := ![(81061/524288:ℚ), (-16897/524288:ℚ), (-14302833/16777216:ℚ)]

private def mixed_100111000110 : ℚ := (2803/8192:ℚ)

private def form_100111000110 : CornerBilinear := cornerBilinearOf 2 shift_100111000110 mixed_100111000110

private theorem check_100111000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111000110) (cross:=mixed_100111000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111000110) (ps:=profiles) box_100111000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt78 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw46,pw56,pw76] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_100111000111 : RayRectangle := box_10011100011.half true true

private theorem check_100111000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111000111) (main:=2) ![(137767/1048576:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (27741/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100011 :=
  adaptiveCornerCheck_split box_10011100011 true check_100111000110 check_100111000111

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_split box_1001110001 false check_10011100010 check_10011100011

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 true check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half false true

private def box_1001110010 : RayRectangle := box_100111001.half true false

private def box_10011100100 : RayRectangle := box_1001110010.half false false

private def pw373 := cornerPower qLo qHi (16071165/16777216:ℚ) (9341244308664,9341244308671) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (3488253/16777216:ℚ) (829618038206,829618038223) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (6473219/16777216:ℚ) (2210345432243,2210345432268) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (14498301/16777216:ℚ) (7934306349473,7934306349489) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw336,pw15,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (33081469/33554432:ℚ) (9777516092566,9777516092570) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (5818493/33554432:ℚ) (622213779348,622213779362) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (12007299/33554432:ℚ) (1961661183836,1961661183861) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (27838589/33554432:ℚ) (7437985127515,7437985127533) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw336,pw251,![pw377,pw378,pw379,pw380]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw149.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw149 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100100 : Fin 3 → ℚ := ![(68727/524288:ℚ), (10097/524288:ℚ), (-14110499/16777216:ℚ)]

private def mixed_10011100100 : ℚ := (8113/32768:ℚ)

private def form_10011100100 : CornerBilinear := cornerBilinearOf 2 shift_10011100100 mixed_10011100100

private theorem check_10011100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100100) (cross:=mixed_10011100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100100) (ps:=profiles) box_10011100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt78 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw61,pw326,pw93] (by decide +kernel) (gx:=gap47Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_10011100101 : RayRectangle := box_1001110010.half false true

private def box_100111001010 : RayRectangle := box_10011100101.half true false

private def pw381 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (16304297/16777216:ℚ) (9556926017038,9556926017044) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (3197097/16777216:ℚ) (722576655609,722576655625) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (6240087/16777216:ℚ) (2085509842567,2085509842592) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (14207145/16777216:ℚ) (7683250119933,7683250119949) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw336,pw381,![pw382,pw383,pw384,pw385]⟩

private def pw386 := cornerPower qLo qHi (16547529/16777216:ℚ) (9783882617068,9783882617072) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (3440329/16777216:ℚ) (811625589634,811625589651) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (6521143/16777216:ℚ) (2236338068623,2236338068648) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (13926089/16777216:ℚ) (7443740541561,7443740541579) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw277,pw381,![pw386,pw387,pw388,pw389]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (11/32:ℚ) (3/8:ℚ) pw56.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((11/32:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw61.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111001010 : Fin 3 → ℚ := ![(30945/262144:ℚ), (10103/262144:ℚ), (-875553/1048576:ℚ)]

private def mixed_100111001010 : ℚ := (1719/8192:ℚ)

private def form_100111001010 : CornerBilinear := cornerBilinearOf 2 shift_100111001010 mixed_100111001010

private theorem check_100111001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111001010) (cross:=mixed_100111001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111001010) (ps:=profiles) box_100111001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt85 pt62 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw43,pw326,pw76] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_100111001011 : RayRectangle := box_10011100101.half true true

private theorem check_100111001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001011 :=
  adaptiveCornerCheck_omitted (r:=box_100111001011) (main:=2) ![⟨(1974967839573,1974967839597),
    (5354505562457,5354505562521),
    (5634096291049,5634096291111)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100101 :=
  adaptiveCornerCheck_split box_10011100101 true check_100111001010 check_100111001011

private theorem check_1001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110010 :=
  adaptiveCornerCheck_split box_1001110010 false check_10011100100 check_10011100101

private def box_1001110011 : RayRectangle := box_100111001.half true true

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
  adaptiveCornerCheck_split box_100111001 true check_1001110010 check_1001110011

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 false check_100111000 check_100111001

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

private def box_10011110 : RayRectangle := box_1001111.half true false

private theorem check_10011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_omitted (r:=box_10011110) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (7142184228789,7142184228836),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10011111 : RayRectangle := box_1001111.half true true

private theorem check_10011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011111) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 true check_10011110 check_10011111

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

private def pw390 := cornerPower qLo qHi (13677899/16777216:ℚ) (7234575082988,7234575083007) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (9483595/16777216:ℚ) (4048838544080,4048838544108) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (11487925/16777216:ℚ) (5486660087762,5486660087787) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (17872203/16777216:ℚ) (11054018978153,11054018978163) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw7,pw140,![pw390,pw391,pw392,pw393]⟩

private def pw394 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw140,pw0,![pw394,pw394,pw395,pw396]⟩

private def pw397 := cornerPower qLo qHi (31971853/33554432:ℚ) (9262840450367,9262840450375) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (23583245/33554432:ℚ) (5718324696311,5718324696336) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (26748403/33554432:ℚ) (6981636256393,6981636256413) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw140,pw140,![pw397,pw398,pw399,pw397]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw400 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_101000 : Fin 3 → ℚ := ![(-1345/32768:ℚ), (826037/4194304:ℚ), (-11451273/16777216:ℚ)]

private def mixed_101000 : ℚ := (83197/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw76,pw93,pw400] (by decide +kernel) (gx:=gap16Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw401 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (14957677/16777216:ℚ) (8336437785310,8336437785323) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (10763373/16777216:ℚ) (4948395384941,4948395384967) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (12305299/16777216:ℚ) (6118149770771,6118149770794) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (17054829/16777216:ℚ) (10263530518795,10263530518800) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw401,pw140,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (33172321/33554432:ℚ) (9820109835855,9820109835860) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (16395105/33554432:ℚ) (3213809248576,3213809248603) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (21353631/33554432:ℚ) (4885471453093,4885471453119) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (28978017/33554432:ℚ) (7926247705196,7926247705212) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw401,pw7,![pw406,pw407,pw408,pw409]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010 : Fin 3 → ℚ := ![(1106569/2097152:ℚ), (-838809/2097152:ℚ), (-4489031/4194304:ℚ)]

private def mixed_1010010 : ℚ := (522991/524288:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt34 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw157,pw18,pw69] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def box_101001100 : RayRectangle := box_10100110.half false false

private def pw410 := cornerPower qLo qHi (31525307/33554432:ℚ) (9058628869465,9058628869474) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (18942395/33554432:ℚ) (4040452744963,4040452744991) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (23000645/33554432:ℚ) (5496047731733,5496047731758) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw401,pw401,![pw410,pw411,pw412,pw410]⟩

private def pw413 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (30943517/33554432:ℚ) (8795097809499,8795097809509) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (22554909/33554432:ℚ) (5328193659008,5328193659034) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (25679587/33554432:ℚ) (6544670900961,6544670900982) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (33040669/33554432:ℚ) (9758410250089,9758410250093) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw413,pw140,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (16275119/16777216:ℚ) (9529832634887,9529832634893) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (9983663/16777216:ℚ) (4392400480379,4392400480407) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (12036433/16777216:ℚ) (5907631403912,5907631403936) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (15226543/16777216:ℚ) (8575187521182,8575187521194) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw413,pw401,![pw418,pw419,pw420,pw421]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw87.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw87.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001100 : Fin 3 → ℚ := ![(39805/1048576:ℚ), (454879/2097152:ℚ), (-6355073/8388608:ℚ)]

private def mixed_101001100 : ℚ := (101/4096:ℚ)

private def form_101001100 : CornerBilinear := cornerBilinearOf 2 shift_101001100 mixed_101001100

private theorem check_101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001100) (cross:=mixed_101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001100) (ps:=profiles) box_101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw31,pw44,pw105] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_101001101 : RayRectangle := box_10100110.half false true

private def box_1010011010 : RayRectangle := box_101001101.half true false

private def pw422 := cornerPower qLo qHi (31742713/33554432:ℚ) (9157841719627,9157841719636) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (21256953/33554432:ℚ) (4850460368912,4850460368939) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (24880391/33554432:ℚ) (6224793609139,6224793609162) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw413,pw413,![pw422,pw423,pw424,pw422]⟩

private def pw425 := cornerPower qLo qHi (32769749/33554432:ℚ) (9631893996517,9631893996522) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (22283989/33554432:ℚ) (5227113016770,5227113016796) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (25950507/33554432:ℚ) (6654443999967,6654443999989) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (30672597/33554432:ℚ) (8673362615534,8673362615545) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw140,pw413,![pw425,pw426,pw427,pw428]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw31.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw31.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw429 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_1010011010 : Fin 3 → ℚ := ![(35/1024:ℚ), (29385/131072:ℚ), (-12616557/16777216:ℚ)]

private def mixed_1010011010 : ℚ := (325/16384:ℚ)

private def form_1010011010 : CornerBilinear := cornerBilinearOf 2 shift_1010011010 mixed_1010011010

private theorem check_1010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011010) (cross:=mixed_1010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011010) (ps:=profiles) box_1010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt95 pt89 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw429,pw55,pw120] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_1010011011 : RayRectangle := box_101001101.half true true

private def box_10100110110 : RayRectangle := box_1010011011.half false false

private def pw430 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (32256197/33554432:ℚ) (9393748476826,9393748476833) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (21770437/33554432:ℚ) (5037474896344,5037474896370) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (25415483/33554432:ℚ) (6438309627300,6438309627322) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (31207621/33554432:ℚ) (8914372003940,8914372003950) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw430,pw413,![pw431,pw432,pw433,pw434]⟩

private def pw435 := cornerPower qLo qHi (33062869/33554432:ℚ) (9768804365537,9768804365542) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (20479957/33554432:ℚ) (4572471335141,4572471335169) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (24608811/33554432:ℚ) (6117445674153,6117445674176) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (29917141/33554432:ℚ) (8337227076942,8337227076956) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw430,pw401,![pw435,pw436,pw437,pw438]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (23/32:ℚ) pw31.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((23/32:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap58Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw87.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110110 : Fin 3 → ℚ := ![(20187/524288:ℚ), (222285/1048576:ℚ), (-6379025/8388608:ℚ)]

private def mixed_10100110110 : ℚ := (853/32768:ℚ)

private def form_10100110110 : CornerBilinear := cornerBilinearOf 2 shift_10100110110 mixed_10100110110

private theorem check_10100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110110) (cross:=mixed_10100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110110) (ps:=profiles) box_10100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt94 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw157,pw44,pw60] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_10100110111 : RayRectangle := box_1010011011.half false true

private def box_101001101110 : RayRectangle := box_10100110111.half true false

private def pw439 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (16329245/16777216:ℚ) (9580114116394,9580114116399) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (10562077/16777216:ℚ) (4802520065695,4802520065722) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (12506595/16777216:ℚ) (6277535841629,6277535841652) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (15280669/16777216:ℚ) (8623551086774,8623551086785) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw430,pw439,![pw440,pw441,pw442,pw443]⟩

private def pw444 := cornerPower qLo qHi (4146457/4194304:ℚ) (9819797818626,9819797818630) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (2704665/4194304:ℚ) (4988742225449,4988742225475) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (3193575/4194304:ℚ) (6491838773291,6491838773313) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (3753241/4194304:ℚ) (8385328613254,8385328613267) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw140,pw439,![pw444,pw445,pw446,pw447]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (23/32:ℚ) (3/4:ℚ) pw429.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((23/32:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw429 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap60Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw157.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw157 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001101110 : Fin 3 → ℚ := ![(4807/131072:ℚ), (113117/524288:ℚ), (-12713047/16777216:ℚ)]

private def mixed_101001101110 : ℚ := (193/8192:ℚ)

private def form_101001101110 : CornerBilinear := cornerBilinearOf 2 shift_101001101110 mixed_101001101110

private theorem check_101001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001101110) (cross:=mixed_101001101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001101110) (ps:=profiles) box_101001101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt99 pt96 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw31,pw44,pw78] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_101001101111 : RayRectangle := box_10100110111.half true true

private def box_1010011011110 : RayRectangle := box_101001101111.half false false

private def pw448 := cornerPower qLo qHi (47/64:ℚ) (6130344405266,6130344405289) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (32915063/33554432:ℚ) (9699678058274,9699678058279) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (21380727/33554432:ℚ) (4895300695484,4895300695511) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (25280905/33554432:ℚ) (6384359442715,6384359442737) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (30293623/33554432:ℚ) (8504127536645,8504127536657) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw448,pw439,![pw449,pw450,pw451,pw452]⟩

private def pw453 := cornerPower qLo qHi (33319223/33554432:ℚ) (9889125710080,9889125710084) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (20736311/33554432:ℚ) (4663518283192,4663518283219) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (24876745/33554432:ℚ) (6223347887118,6223347887141) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (29649207/33554432:ℚ) (8219192879958,8219192879972) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw448,pw401,![pw453,pw454,pw455,pw456]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (23/32:ℚ) (47/64:ℚ) pw429.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((23/32:ℚ):ℝ) ((47/64:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw429 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap62Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-5/8:ℚ) pw87.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011011110 : Fin 3 → ℚ := ![(5085/131072:ℚ), (109835/524288:ℚ), (-12782429/16777216:ℚ)]

private def mixed_1010011011110 : ℚ := (219/8192:ℚ)

private def form_1010011011110 : CornerBilinear := cornerBilinearOf 2 shift_1010011011110 mixed_1010011011110

private theorem check_1010011011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011011110) (cross:=mixed_1010011011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011011110) (ps:=profiles) box_1010011011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt98 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw157,pw44,pw78] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_1010011011111 : RayRectangle := box_101001101111.half false true

private theorem check_1010011011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011111 :=
  adaptiveCornerCheck_omitted (r:=box_1010011011111) (main:=2) ![⟨(6234031151745,6234031151768),
    (8347703019937,8347703019968),
    (8451144436577,8451144436606)⟩,⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9248618931175,9248618931191),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101111 :=
  adaptiveCornerCheck_split box_101001101111 false check_1010011011110 check_1010011011111

private theorem check_10100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110111 :=
  adaptiveCornerCheck_split box_10100110111 true check_101001101110 check_101001101111

private theorem check_1010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011 :=
  adaptiveCornerCheck_split box_1010011011 false check_10100110110 check_10100110111

private theorem check_101001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101 :=
  adaptiveCornerCheck_split box_101001101 true check_1010011010 check_1010011011

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_split box_10100110 false check_101001100 check_101001101

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def pw457 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (32343897/33554432:ℚ) (9434261013768,9434261013775) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (17663833/33554432:ℚ) (3616816851125,3616816851153) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (22182055/33554432:ℚ) (5189266561275,5189266561301) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (30246745/33554432:ℚ) (8483279269391,8483279269404) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw401,pw457,![pw458,pw459,pw460,pw461]⟩

private def pw462 := cornerPower qLo qHi (33366549/33554432:ℚ) (9911397861554,9911397861557) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (18686485/33554432:ℚ) (3954278261731,3954278261758) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (23256555/33554432:ℚ) (5593283390117,5593283390142) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (29172245/33554432:ℚ) (8010616058347,8010616058362) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw413,pw457,![pw462,pw463,pw464,pw465]⟩

private def pw466 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap63Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw466.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw466 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011100 : Fin 3 → ℚ := ![(46435/1048576:ℚ), (51799/262144:ℚ), (-12912581/16777216:ℚ)]

private def mixed_1010011100 : ℚ := (2279/65536:ℚ)

private def form_1010011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011100 mixed_1010011100

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100) (cross:=mixed_1010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100) (ps:=profiles) box_1010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt103 pt94 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw87,pw429,pw60] (by decide +kernel) (gx:=gap53Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_1010011101 : RayRectangle := box_101001110.half true true

private def box_10100111010 : RayRectangle := box_1010011101.half false false

private def box_101001110100 : RayRectangle := box_10100111010.half true false

private def pw467 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (32756839/33554432:ℚ) (9625880407203,9625880407208) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (17028199/33554432:ℚ) (3412713926414,3412713926442) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (21769113/33554432:ℚ) (5036989333999,5036989334025) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (29611111/33554432:ℚ) (8202460751538,8202460751552) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw401,pw467,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (32855139/33554432:ℚ) (9671704285519,9671704285524) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (18175075/33554432:ℚ) (3784131347376,3784131347403) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (22719389/33554432:ℚ) (5389909322181,5389909322206) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (29709411/33554432:ℚ) (8245660701962,8245660701975) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw439,pw457,![pw472,pw473,pw474,pw475]⟩

private def pw476 := cornerPower qLo qHi (33267401/33554432:ℚ) (9864758907463,9864758907467) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (17538761/33554432:ℚ) (3576310844794,3576310844822) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (22307127/33554432:ℚ) (5235717912559,5235717912585) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (29073097/33554432:ℚ) (7967507164247,7967507164262) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw439,pw467,![pw476,pw477,pw478,pw479]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (21/32:ℚ) pw87.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((21/32:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap65Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw32.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001110100 : Fin 3 → ℚ := ![(12643/262144:ℚ), (48873/262144:ℚ), (-13019597/16777216:ℚ)]

private def mixed_101001110100 : ℚ := (85/2048:ℚ)

private def form_101001110100 : CornerBilinear := cornerBilinearOf 2 shift_101001110100 mixed_101001110100

private theorem check_101001110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110100) (cross:=mixed_101001110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110100) (ps:=profiles) box_101001110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw466,pw31,pw93] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_101001110101 : RayRectangle := box_10100111010.half true true

private theorem check_101001110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110101 :=
  adaptiveCornerCheck_omitted (r:=box_101001110101) (main:=2) ![⟨(4937128221282,4937128221309),
    (7596218781107,7596218781148),
    (7816141442623,7816141442661)⟩,⟨(3499936163738,3499936163766),
    (6907329645557,6907329645606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (9053944576526,9053944576545),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111010 :=
  adaptiveCornerCheck_split box_10100111010 true check_101001110100 check_101001110101

private def box_10100111011 : RayRectangle := box_1010011101.half false true

private theorem check_10100111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10100111011) (main:=2) ![(267227/524288:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(18105/32768:ℚ), (421659/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_split box_1010011101 false check_10100111010 check_10100111011

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 true check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half false true

private def box_1010011110 : RayRectangle := box_101001111.half true false

private def box_10100111100 : RayRectangle := box_1010011110.half false false

private def box_101001111000 : RayRectangle := box_10100111100.half true false

private def pw480 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (2059829/2097152:ℚ) (9719396253491,9719396253496) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (1207861/2097152:ℚ) (4170829717932,4170829717959) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (1479115/2097152:ℚ) (5750099466969,5750099466993) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (1863221/2097152:ℚ) (8290630267287,8290630267301) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw413,pw480,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower qLo qHi (16734695/16777216:ℚ) (9959859719827,9959859719831) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (9918951/16777216:ℚ) (4347361248808,4347361248835) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (12101145/16777216:ℚ) (5958051222458,5958051222482) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (14637543/16777216:ℚ) (8055421286488,8055421286503) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw430,pw480,![pw485,pw486,pw487,pw488]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw17.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001111000 : Fin 3 → ℚ := ![(21757/524288:ℚ), (13269/65536:ℚ), (-3214465/4194304:ℚ)]

private def mixed_101001111000 : ℚ := (505/16384:ℚ)

private def form_101001111000 : CornerBilinear := cornerBilinearOf 2 shift_101001111000 mixed_101001111000

private theorem check_101001111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001111000) (cross:=mixed_101001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001111000) (ps:=profiles) box_101001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt108 pt98 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw87,pw18,pw78] (by decide +kernel) (gx:=gap57Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_101001111001 : RayRectangle := box_10100111100.half true true

private theorem check_101001111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001111001) (main:=2) ![(575753/1048576:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(310803/524288:ℚ), (459345/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111100 :=
  adaptiveCornerCheck_split box_10100111100 true check_101001111000 check_101001111001

private def box_10100111101 : RayRectangle := box_1010011110.half false true

private theorem check_10100111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10100111101) (main:=2) ![(618193/1048576:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011110 :=
  adaptiveCornerCheck_split box_1010011110 false check_10100111100 check_10100111101

private def box_1010011111 : RayRectangle := box_101001111.half true true

private theorem check_1010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010011111) (main:=2) ![(575753/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (421659/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_10101000 : RayRectangle := box_1010100.half true false

private def pw489 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (30398521/33554432:ℚ) (8550847679133,8550847679145) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (26204217/33554432:ℚ) (6757853616367,6757853616388) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (28321735/33554432:ℚ) (7643621139563,7643621139580) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (34592825/33554432:ℚ) (10494911550160,10494911550167) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw140,pw489,![pw490,pw491,pw492,pw493]⟩

private def pw494 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw489,pw0,![pw494,pw494,pw495,pw496]⟩

private def pw497 := cornerPower qLo qHi (16229277/16777216:ℚ) (9487323175942,9487323175949) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (14132125/16777216:ℚ) (7619046064337,7619046064354) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (15228003/16777216:ℚ) (8576490766998,8576490767010) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw489,pw489,![pw497,pw498,pw499,pw497]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw18.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap68Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw76.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw500 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_10101000 : Fin 3 → ℚ := ![(43475/2097152:ℚ), (68295/262144:ℚ), (-12116651/16777216:ℚ)]

private def mixed_10101000 : ℚ := (227/65536:ℚ)

private def form_10101000 : CornerBilinear := cornerBilinearOf 2 shift_10101000 mixed_10101000

private theorem check_10101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101000) (cross:=mixed_10101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101000) (ps:=profiles) box_10101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt110 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw78,pw60,pw500] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def box_101010010 : RayRectangle := box_10101001.half false false

private def pw501 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (15714261/16777216:ℚ) (9014589623196,9014589623205) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (13617109/16777216:ℚ) (7183679567803,7183679567822) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (14694443/16777216:ℚ) (8105108490503,8105108490517) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (16762837/16777216:ℚ) (9986419402211,9986419402215) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw501,pw489,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower qLo qHi (33000345/33554432:ℚ) (9739540864451,9739540864456) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (24611737/33554432:ℚ) (6118598564243,6118598564267) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (27817063/33554432:ℚ) (7428871481154,7428871481172) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (30903193/33554432:ℚ) (8776938973497,8776938973508) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw501,pw140,![pw506,pw507,pw508,pw509]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw18.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap70Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010010 : Fin 3 → ℚ := ![(14569/524288:ℚ), (31607/131072:ℚ), (-12401373/16777216:ℚ)]

private def mixed_101010010 : ℚ := (1509/131072:ℚ)

private def form_101010010 : CornerBilinear := cornerBilinearOf 2 shift_101010010 mixed_101010010

private theorem check_101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010010) (cross:=mixed_101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010010) (ps:=profiles) box_101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt89 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw55,pw93,pw105] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_101010011 : RayRectangle := box_10101001.half false true

private def box_1010100110 : RayRectangle := box_101010011.half true false

private def pw510 := cornerPower qLo qHi (16105469/16777216:ℚ) (9372866509509,9372866509516) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (12959741/16777216:ℚ) (6641838943494,6641838943515) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (14303235/16777216:ℚ) (7765776503512,7765776503528) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw501,pw501,![pw510,pw511,pw512,pw510]⟩

private def pw513 := cornerPower qLo qHi (33240399/33554432:ℚ) (9852071309663,9852071309667) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (26948943/33554432:ℚ) (7064780016784,7064780016803) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (29674161/33554432:ℚ) (8230159735792,8230159735806) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (31143247/33554432:ℚ) (8885244893322,8885244893333) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw489,pw501,![pw513,pw514,pw515,pw516]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw55.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap72Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw55.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100110 : Fin 3 → ℚ := ![(13269/524288:ℚ), (258737/1048576:ℚ), (-3079659/4194304:ℚ)]

private def mixed_1010100110 : ℚ := (571/65536:ℚ)

private def form_1010100110 : CornerBilinear := cornerBilinearOf 2 shift_1010100110 mixed_1010100110

private theorem check_1010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100110) (cross:=mixed_1010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100110) (ps:=profiles) box_1010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt115 pt112 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw86,pw78,pw120] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_1010100111 : RayRectangle := box_101010011.half true true

private def box_10101001110 : RayRectangle := box_1010100111.half false false

private def pw517 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (8181415/8388608:ℚ) (9611362677317,9611362677322) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (6608551/8388608:ℚ) (6852101572990,6852101573011) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (7285081/8388608:ℚ) (7996727648973,7996727648988) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (7919271/8388608:ℚ) (9127850019124,9127850019133) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw517,pw501,![pw518,pw519,pw520,pw521]⟩

private def pw522 := cornerPower qLo qHi (8378661/8388608:ℚ) (9981212433202,9981212433205) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (6281509/8388608:ℚ) (6322482520256,6322482520279) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (7087835/8388608:ℚ) (7656288790681,7656288790698) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (7592229/8388608:ℚ) (8537652447100,8537652447112) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw517,pw140,![pw522,pw523,pw524,pw525]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw55.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap74Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101001110 : Fin 3 → ℚ := ![(15065/524288:ℚ), (248171/1048576:ℚ), (-12456215/16777216:ℚ)]

private def mixed_10101001110 : ℚ := (423/32768:ℚ)

private def form_10101001110 : CornerBilinear := cornerBilinearOf 2 shift_10101001110 mixed_10101001110

private theorem check_10101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001110) (cross:=mixed_10101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001110) (ps:=profiles) box_10101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt114 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw55,pw76,pw60] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_10101001111 : RayRectangle := box_1010100111.half false true

private def box_101010011110 : RayRectangle := box_10101001111.half true false

private def box_1010100111100 : RayRectangle := box_101010011110.half false false

private def pw526 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (16559639/16777216:ℚ) (9795233617950,9795233617954) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (12889623/16777216:ℚ) (6584973004107,6584973004129) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (14373353/16777216:ℚ) (7826202101393,7826202101409) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (15511063/16777216:ℚ) (8830537075601,8830537075612) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw517,pw526,![pw527,pw528,pw529,pw530]⟩

private def pw531 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (32983027/33554432:ℚ) (9731441143418,9731441143423) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (26691571/33554432:ℚ) (6958139860866,6958139860886) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (29407245/33554432:ℚ) (8113134932243,8113134932257) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (31410163/33554432:ℚ) (9006244825673,9006244825682) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw531,pw501,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (33376551/33554432:ℚ) (9916107282745,9916107282749) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (26036519/33554432:ℚ) (6689435662856,6689435662877) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (29013721/33554432:ℚ) (7941731995106,7941731995121) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (30755111/33554432:ℚ) (8710373122794,8710373122805) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw531,pw526,![pw536,pw537,pw538,pw539]⟩

private def gap75Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (55/64:ℚ) pw86.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap76Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw44.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100111100 : Fin 3 → ℚ := ![(7221/262144:ℚ), (62797/262144:ℚ), (-6208335/8388608:ℚ)]

private def mixed_1010100111100 : ℚ := (47/4096:ℚ)

private def form_1010100111100 : CornerBilinear := cornerBilinearOf 2 shift_1010100111100 mixed_1010100111100

private theorem check_1010100111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100111100) (cross:=mixed_1010100111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100111100) (ps:=profiles) box_1010100111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt119 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw55,pw93,pw60] (by decide +kernel) (gx:=gap75Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private def box_1010100111101 : RayRectangle := box_101010011110.half false true

private def box_10101001111010 : RayRectangle := box_1010100111101.half true false

private def pw540 := cornerPower qLo qHi (51/64:ℚ) (6977617654195,6977617654214) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (33179575/33554432:ℚ) (9823513641890,9823513641895) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (26363831/33554432:ℚ) (6823211795601,6823211795621) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (29210697/33554432:ℚ) (8027357827770,8027357827785) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (31082423/33554432:ℚ) (8857756379379,8857756379389) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw531,pw540,![pw541,pw542,pw543,pw544]⟩

private def pw545 := cornerPower qLo qHi (16718451/16777216:ℚ) (9944540944029,9944540944033) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (13310579/16777216:ℚ) (6929069159078,6929069159098) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (14738829/16777216:ℚ) (8143946240352,8143946240367) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (15407731/16777216:ℚ) (8737479535205,8737479535216) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw489,pw540,![pw545,pw546,pw547,pw548]⟩

private def pw549 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (55/64:ℚ) (7/8:ℚ) pw549.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((55/64:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw549 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw550 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def gap78Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-51/64:ℚ) pw550.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-51/64:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw550 (B:=(51/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101001111010 : Fin 3 → ℚ := ![(889/32768:ℚ), (63121/262144:ℚ), (-12399547/16777216:ℚ)]

private def mixed_10101001111010 : ℚ := (45/4096:ℚ)

private def form_10101001111010 : CornerBilinear := cornerBilinearOf 2 shift_10101001111010 mixed_10101001111010

private theorem check_10101001111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001111010) (cross:=mixed_10101001111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001111010) (ps:=profiles) box_10101001111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt122 pt116 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw55,pw93,pw78] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private def box_10101001111011 : RayRectangle := box_1010100111101.half true true

private theorem check_10101001111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101001111011) (main:=2) ![(205699/262144:ℚ), (706421/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (731927/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010100111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111101 :=
  adaptiveCornerCheck_split box_1010100111101 true check_10101001111010 check_10101001111011

private theorem check_101010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011110 :=
  adaptiveCornerCheck_split box_101010011110 false check_1010100111100 check_1010100111101

private def box_101010011111 : RayRectangle := box_10101001111.half true true

private theorem check_101010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010011111) (main:=2) ![(798991/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (709335/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111 :=
  adaptiveCornerCheck_split box_10101001111 true check_101010011110 check_101010011111

private theorem check_1010100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111 :=
  adaptiveCornerCheck_split box_1010100111 false check_10101001110 check_10101001111

private theorem check_101010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011 :=
  adaptiveCornerCheck_split box_101010011 true check_1010100110 check_1010100111

private theorem check_10101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001 :=
  adaptiveCornerCheck_split box_10101001 false check_101010010 check_101010011

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_split box_1010100 true check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half false false

private def pw551 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw551,pw0,![pw552,pw552,pw553,pw554]⟩

private def pw555 := cornerPower qLo qHi (4186077/4194304:ℚ) (9968929281713,9968929281716) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (3661789/4194304:ℚ) (8063807799270,8063807799285) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (3940387/4194304:ℚ) (9057621933233,9057621933242) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (3923933/4194304:ℚ) (8997748418833,8997748418842) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw551,pw489,![pw555,pw556,pw557,pw558]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw76.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100 : Fin 3 → ℚ := ![(10685/524288:ℚ), (136751/524288:ℚ), (-6055753/8388608:ℚ)]

private def mixed_101010100 : ℚ := (51/16384:ℚ)

private def form_101010100 : CornerBilinear := cornerBilinearOf 2 shift_101010100 mixed_101010100

private theorem check_101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100) (cross:=mixed_101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100) (ps:=profiles) box_101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt112 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw60,pw120,pw181] (by decide +kernel) (gx:=gap79Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def box_10101010100 : RayRectangle := box_1010101010.half false false

private def pw559 := cornerPower qLo qHi (16356785/16777216:ℚ) (9605735444133,9605735444138) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (15308209/16777216:ℚ) (8648197601423,8648197601435) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (16149071/16777216:ℚ) (9413116712936,9413116712943) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw551,pw551,![pw559,pw560,pw561,pw559]⟩

private def pw562 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw562,pw0,![pw563,pw563,pw564,pw565]⟩

private def pw566 := cornerPower qLo qHi (33228757/33554432:ℚ) (9846602870154,9846602870158) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (31131605/33554432:ℚ) (8879981029934,8879981029945) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (32831531/33554432:ℚ) (9660691768370,9660691768375) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (32180181/33554432:ℚ) (9358685383971,9358685383978) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw562,pw551,![pw566,pw567,pw568,pw569]⟩

private def gap80Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw78.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap81Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw78.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010100 : Fin 3 → ℚ := ![(2459/131072:ℚ), (69531/262144:ℚ), (-3009381/4194304:ℚ)]

private def mixed_10101010100 : ℚ := (49/32768:ℚ)

private def form_10101010100 : CornerBilinear := cornerBilinearOf 2 shift_10101010100 mixed_10101010100

private theorem check_10101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010100) (cross:=mixed_10101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010100) (ps:=profiles) box_10101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt126 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw60,pw105,pw105] (by decide +kernel) (gx:=gap80Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def box_101010101010 : RayRectangle := box_10101010101.half true false

private def pw570 := cornerPower qLo qHi (8210889/8388608:ℚ) (9666300539081,9666300539086) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (7948745/8388608:ℚ) (9181753103486,9181753103494) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (8304183/8388608:ℚ) (9840955705758,9840955705762) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw562,pw562,![pw570,pw571,pw572,pw570]⟩

private def pw573 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw573,pw573,pw574,pw573]⟩

private def pw575 := cornerPower qLo qHi (8339695/8388608:ℚ) (9907740413608,9907740413611) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (8077551/8388608:ℚ) (9418689104837,9418689104844) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (8437521/8388608:ℚ) (10092574808404,10092574808407) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw0,pw562,![pw575,pw576,pw577,pw576]⟩

private def gap82Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw60.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap83Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw60.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010101010 : Fin 3 → ℚ := ![(9405/524288:ℚ), (140215/524288:ℚ), (-12000659/16777216:ℚ)]

private def mixed_101010101010 : ℚ := (11/16384:ℚ)

private def form_101010101010 : CornerBilinear := cornerBilinearOf 2 shift_101010101010 mixed_101010101010

private theorem check_101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101010) (cross:=mixed_101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101010) (ps:=profiles) box_101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt129 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw120,pw105,pw120] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_101010101011 : RayRectangle := box_10101010101.half true true

private def box_1010101010110 : RayRectangle := box_101010101011.half false false

private def pw578 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (2068823/2097152:ℚ) (9786745685566,9786745685570) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (2003287/2097152:ℚ) (9299942617414,9299942617422) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (2092713/2097152:ℚ) (9966472189092,9966472189095) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (2036055/2097152:ℚ) (9542198396312,9542198396318) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw578,pw562,![pw579,pw580,pw581,pw582]⟩

private def pw583 := cornerPower qLo qHi (2092897/2097152:ℚ) (9967861117209,9967861117212) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (1961825/2097152:ℚ) (8996719908810,8996719908819) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (2068639/2097152:ℚ) (9785366125914,9785366125918) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (1994593/2097152:ℚ) (9236053957541,9236053957549) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw578,pw551,![pw583,pw584,pw585,pw586]⟩

private def gap84Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw60.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap85Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw78.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101010110 : Fin 3 → ℚ := ![(5059/262144:ℚ), (138033/524288:ℚ), (-12068301/16777216:ℚ)]

private def mixed_1010101010110 : ℚ := (17/8192:ℚ)

private def form_1010101010110 : CornerBilinear := cornerBilinearOf 2 shift_1010101010110 mixed_1010101010110

private theorem check_1010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101010110) (cross:=mixed_1010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101010110) (ps:=profiles) box_1010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt128 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw60,pw120,pw120] (by decide +kernel) (gx:=gap84Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_1010101010111 : RayRectangle := box_101010101011.half false true

private theorem check_1010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101010111) (main:=2) ![(255621/262144:ℚ), (945701/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (997169/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101011 :=
  adaptiveCornerCheck_split box_101010101011 false check_1010101010110 check_1010101010111

private theorem check_10101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101 :=
  adaptiveCornerCheck_split box_10101010101 true check_101010101010 check_101010101011

private theorem check_1010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010 :=
  adaptiveCornerCheck_split box_1010101010 false check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half true true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def box_101010101100 : RayRectangle := box_10101010110.half true false

private def box_1010101011000 : RayRectangle := box_101010101100.half false false

private def pw587 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (33100323/33554432:ℚ) (9786349710862,9786349710867) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (29954595/33554432:ℚ) (8353776303684,8353776303697) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (31911389/33554432:ℚ) (9235091159355,9235091159363) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (32051747/33554432:ℚ) (9299554029343,9299554029350) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw551,pw587,![pw588,pw589,pw590,pw591]⟩

private def pw592 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (32971163/33554432:ℚ) (9725893722948,9725893722953) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (30874011/33554432:ℚ) (8763806280599,8763806280610) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (32564837/33554432:ℚ) (9536607960453,9536607960459) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (32446875/33554432:ℚ) (9481913223256,9481913223262) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw592,pw551,![pw593,pw594,pw595,pw596]⟩

private def pw597 := cornerPower qLo qHi (16678943/16777216:ℚ) (9907319573070,9907319573074) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (15106079/16777216:ℚ) (8467909345844,8467909345857) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (16089057/16777216:ℚ) (9357732636786,9357732636793) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (15892511/16777216:ℚ) (9177195690543,9177195690551) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw592,pw587,![pw597,pw598,pw599,pw600]⟩

private def gap86Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw78.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap87Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw93.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101011000 : Fin 3 → ℚ := ![(5451/262144:ℚ), (135735/524288:ℚ), (-3034341/4194304:ℚ)]

private def mixed_1010101011000 : ℚ := (15/4096:ℚ)

private def form_1010101011000 : CornerBilinear := cornerBilinearOf 2 shift_1010101011000 mixed_1010101011000

private theorem check_1010101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101011000) (cross:=mixed_1010101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101011000) (ps:=profiles) box_1010101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw78,pw120,pw120] (by decide +kernel) (gx:=gap86Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_1010101011001 : RayRectangle := box_101010101100.half false true

private def box_10101010110010 : RayRectangle := box_1010101011001.half true false

private def pw601 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (33164335/33554432:ℚ) (9816363055786,9816363055790) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (30542895/33554432:ℚ) (8615304244930,8615304244941) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (32371665/33554432:ℚ) (9447101697815,9447101697821) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (32115759/33554432:ℚ) (9329008033474,9329008033481) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw592,pw601,![pw602,pw603,pw604,pw605]⟩

private def pw606 := cornerPower qLo qHi (8355479/8388608:ℚ) (9937477662931,9937477662934) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (7700119/8388608:ℚ) (8730745731900,8730745731911) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (8159593/8388608:ℚ) (9570762210767,9570762210773) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (7962263/8388608:ℚ) (9206514457876,9206514457884) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw562,pw601,![pw606,pw607,pw608,pw609]⟩

private def pw610 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap88Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) pw610.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw610 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw611 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap89Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw611.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw611 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010110010 : Fin 3 → ℚ := ![(2665/131072:ℚ), (68179/262144:ℚ), (-12118613/16777216:ℚ)]

private def mixed_10101010110010 : ℚ := (13/4096:ℚ)

private def form_10101010110010 : CornerBilinear := cornerBilinearOf 2 shift_10101010110010 mixed_10101010110010

private theorem check_10101010110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010110010) (cross:=mixed_10101010110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010110010) (ps:=profiles) box_10101010110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt137 pt128 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw78,pw120,pw60] (by decide +kernel) (gx:=gap88Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_10101010110011 : RayRectangle := box_1010101011001.half true true

private theorem check_10101010110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101010110011) (main:=2) ![(971045/1048576:ℚ), (447885/524288:ℚ), (1:ℚ)] ![(997169/1048576:ℚ), (460929/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011001 :=
  adaptiveCornerCheck_split box_1010101011001 true check_10101010110010 check_10101010110011

private theorem check_101010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101100 :=
  adaptiveCornerCheck_split box_101010101100 false check_1010101011000 check_1010101011001

private def box_101010101101 : RayRectangle := box_10101010110.half true true

private theorem check_101010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010101101) (main:=2) ![(945701/1048576:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(997169/1048576:ℚ), (448621/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110 :=
  adaptiveCornerCheck_split box_10101010110 true check_101010101100 check_101010101101

private def box_10101010111 : RayRectangle := box_1010101011.half false true

private theorem check_10101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101010111) (main:=2) ![(31145/32768:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(1:ℚ), (29585/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011 :=
  adaptiveCornerCheck_split box_1010101011 false check_10101010110 check_10101010111

private theorem check_101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101 :=
  adaptiveCornerCheck_split box_101010101 true check_1010101010 check_1010101011

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_split box_10101010 false check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def box_10101011000 : RayRectangle := box_1010101100.half false false

private def box_101010110000 : RayRectangle := box_10101011000.half true false

private def pw612 := cornerPower qLo qHi (32848651/33554432:ℚ) (9668677341088,9668677341093) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (27605771/33554432:ℚ) (7339634126637,7339634126656) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (30065909/33554432:ℚ) (8403032367214,8403032367226) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (31800075/33554432:ℚ) (9184085221846,9184085221854) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw489,pw517,![pw612,pw613,pw614,pw615]⟩

private def pw616 := cornerPower qLo qHi (16486791/16777216:ℚ) (9727024714686,9727024714691) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (14389639/16777216:ℚ) (7840261614097,7840261614113) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (15494777/16777216:ℚ) (8815846271434,8815846271444) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (15962503/16777216:ℚ) (9241337851503,9241337851511) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw587,pw489,![pw616,pw617,pw618,pw619]⟩

private def pw620 := cornerPower qLo qHi (16681779/16777216:ℚ) (9909989715714,9909989715718) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (14060339/16777216:ℚ) (7557796118293,7557796118310) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (15299789/16777216:ℚ) (8640659492186,8640659492197) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (15633203/16777216:ℚ) (8941000997117,8941000997127) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw587,pw517,![pw620,pw621,pw622,pw623]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw76.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap91Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw86.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010110000 : Fin 3 → ℚ := ![(1581/65536:ℚ), (130803/524288:ℚ), (-6139067/8388608:ℚ)]

private def mixed_101010110000 : ℚ := (121/16384:ℚ)

private def form_101010110000 : CornerBilinear := cornerBilinearOf 2 shift_101010110000 mixed_101010110000

private theorem check_101010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010110000) (cross:=mixed_101010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010110000) (ps:=profiles) box_101010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt139 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw76,pw78,pw60] (by decide +kernel) (gx:=gap90Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private def box_101010110001 : RayRectangle := box_10101011000.half true true

private def box_1010101100010 : RayRectangle := box_101010110001.half false false

private def pw624 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (33106103/33554432:ℚ) (9789058389664,9789058389669) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (27863223/33554432:ℚ) (7448419693450,7448419693468) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (30332745/33554432:ℚ) (8521540896269,8521540896281) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (31533239/33554432:ℚ) (9062241610210,9062241610219) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw624,pw517,![pw625,pw626,pw627,pw628]⟩

private def pw629 := cornerPower qLo qHi (2093611/2097152:ℚ) (9973251438552,9973251438555) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (1700395/2097152:ℚ) (7172019691390,7172019691409) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (1871317/2097152:ℚ) (8347799705243,8347799705256) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (1929771/2097152:ℚ) (8764852327672,8764852327683) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw624,pw501,![pw629,pw630,pw631,pw632]⟩

private def gap92Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (57/64:ℚ) pw76.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap93Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw55.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100010 : Fin 3 → ℚ := ![(6717/262144:ℚ), (32085/131072:ℚ), (-12344719/16777216:ℚ)]

private def mixed_1010101100010 : ℚ := (75/8192:ℚ)

private def form_1010101100010 : CornerBilinear := cornerBilinearOf 2 shift_1010101100010 mixed_1010101100010

private theorem check_1010101100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100010) (cross:=mixed_1010101100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100010) (ps:=profiles) box_1010101100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt116 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw86,pw93,pw60] (by decide +kernel) (gx:=gap92Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

private def box_1010101100011 : RayRectangle := box_101010110001.half false true

private theorem check_1010101100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101100011) (main:=2) ![(871187/1048576:ℚ), (188043/262144:ℚ), (1:ℚ)] ![(448621/524288:ℚ), (801257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110001 :=
  adaptiveCornerCheck_split box_101010110001 false check_1010101100010 check_1010101100011

private theorem check_10101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011000 :=
  adaptiveCornerCheck_split box_10101011000 true check_101010110000 check_101010110001

private def box_10101011001 : RayRectangle := box_1010101100.half false true

private def box_101010110010 : RayRectangle := box_10101011001.half true false

private def box_1010101100100 : RayRectangle := box_101010110010.half false false

private def box_10101011001000 : RayRectangle := box_1010101100100.half true false

private def pw633 := cornerPower qLo qHi (33168369/33554432:ℚ) (9818255615775,9818255615779) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (28449777/33554432:ℚ) (7698464526771,7698464526787) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (30794767/33554432:ℚ) (8728180956136,8728180956147) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (31595505/33554432:ℚ) (9090619996353,9090619996362) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw587,pw531,![pw633,pw634,pw635,pw636]⟩

private def pw637 := cornerPower qLo qHi (16615549/16777216:ℚ) (9847702386476,9847702386480) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (14518397/16777216:ℚ) (7951744341023,7951744341039) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (15628163/16777216:ℚ) (8936432779870,8936432779879) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (15829117/16777216:ℚ) (9119242499029,9119242499038) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw601,pw489,![pw637,pw638,pw639,pw640]⟩

private def pw641 := cornerPower qLo qHi (16712929/16777216:ℚ) (9939335447773,9939335447776) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (14353633/16777216:ℚ) (7809190526255,7809190526271) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (15530783/16777216:ℚ) (8848337603865,8848337603875) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (15664353/16777216:ℚ) (8969254231693,8969254231703) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw601,pw531,![pw641,pw642,pw643,pw644]⟩

private def gap94Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw93.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap95Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-55/64:ℚ) pw549.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-55/64:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw549 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101011001000 : Fin 3 → ℚ := ![(1535/65536:ℚ), (65791/262144:ℚ), (-6128103/8388608:ℚ)]

private def mixed_10101011001000 : ℚ := (27/4096:ℚ)

private def form_10101011001000 : CornerBilinear := cornerBilinearOf 2 shift_10101011001000 mixed_10101011001000

private theorem check_10101011001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101011001000) (cross:=mixed_10101011001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101011001000) (ps:=profiles) box_10101011001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt144 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw76,pw78,pw60] (by decide +kernel) (gx:=gap94Cap) (gy:=gap95Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) hp (by decide +kernel) hx hy)

private def box_10101011001001 : RayRectangle := box_1010101100100.half true true

private theorem check_10101011001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101011001001) (main:=2) ![(447885/524288:ℚ), (798991/1048576:ℚ), (1:ℚ)] ![(460929/524288:ℚ), (412439/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100100 :=
  adaptiveCornerCheck_split box_1010101100100 true check_10101011001000 check_10101011001001

private def box_1010101100101 : RayRectangle := box_101010110010.half false true

private theorem check_1010101100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101100101) (main:=2) ![(28769/32768:ℚ), (798991/1048576:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (424375/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110010 :=
  adaptiveCornerCheck_split box_101010110010 false check_1010101100100 check_1010101100101

private def box_101010110011 : RayRectangle := box_10101011001.half true true

private theorem check_101010110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010110011) (main:=2) ![(447885/524288:ℚ), (188043/262144:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (801257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011001 :=
  adaptiveCornerCheck_split box_10101011001 true check_101010110010 check_101010110011

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_split box_1010101100 false check_10101011000 check_10101011001

private def box_1010101101 : RayRectangle := box_101010110.half true true

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101101) (main:=2) ![(423431/524288:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010111) (main:=2) ![(945701/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(1:ℚ), (424375/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def box_10101100000 : RayRectangle := box_1010110000.half false false

private def pw645 := cornerPower qLo qHi (32486081/33554432:ℚ) (9500078752639,9500078752646) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (24097473/33554432:ℚ) (5917205395830,5917205395854) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (27282751/33554432:ℚ) (7203980427019,7203980427038) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (31437505/33554432:ℚ) (9018673745108,9018673745118) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw526,pw140,![pw645,pw646,pw647,pw648]⟩

private def pw649 := cornerPower qLo qHi (8320841/8388608:ℚ) (9872262375726,9872262375730) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (5699401/8388608:ℚ) (5419348841918,5419348841944) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (6621367/8388608:ℚ) (6873175003384,6873175003404) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (7534409/8388608:ℚ) (8434827905658,8434827905670) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw526,pw413,![pw649,pw650,pw651,pw652]⟩

private def gap96Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw18.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101100000 : Fin 3 → ℚ := ![(2177/65536:ℚ), (3687/16384:ℚ), (-12604461/16777216:ℚ)]

private def mixed_10101100000 : ℚ := (613/32768:ℚ)

private def form_10101100000 : CornerBilinear := cornerBilinearOf 2 shift_10101100000 mixed_10101100000

private theorem check_10101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101100000) (cross:=mixed_10101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101100000) (ps:=profiles) box_10101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt96 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw429,pw86,pw60] (by decide +kernel) (gx:=gap96Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_10101100001 : RayRectangle := box_1010110000.half false true

private def box_101011000010 : RayRectangle := box_10101100001.half true false

private def pw653 := cornerPower qLo qHi (8220943/8388608:ℚ) (9685067047027,9685067047032) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (5861647/8388608:ℚ) (5665894817899,5665894817924) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (6721265/8388608:ℚ) (7038254742221,7038254742241) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (7696655/8388608:ℚ) (8724521387309,8724521387320) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw526,pw430,![pw653,pw654,pw655,pw656]⟩

private def pw657 := cornerPower qLo qHi (33397761/33554432:ℚ) (9926096699357,9926096699360) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (23960577/33554432:ℚ) (5864015135668,5864015135692) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (27419647/33554432:ℚ) (7261356466516,7261356466535) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (30252033/33554432:ℚ) (8485630080658,8485630080670) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw501,pw430,![pw657,pw658,pw659,pw660]⟩

private def gap97Cap : ℚ := cornerBlendUpper qHi (25/32:ℚ) (13/16:ℚ) pw44.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((25/32:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap98Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw429.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw429 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000010 : Fin 3 → ℚ := ![(1039/32768:ℚ), (59861/262144:ℚ), (-12561849/16777216:ℚ)]

private def mixed_101011000010 : ℚ := (275/16384:ℚ)

private def form_101011000010 : CornerBilinear := cornerBilinearOf 2 shift_101011000010 mixed_101011000010

private theorem check_101011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000010) (cross:=mixed_101011000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000010) (ps:=profiles) box_101011000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt149 pt114 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw18,pw86,pw78] (by decide +kernel) (gx:=gap97Cap) (gy:=gap98Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) hp (by decide +kernel) hx hy)

private def box_101011000011 : RayRectangle := box_10101100001.half true true

private def box_1010110000110 : RayRectangle := box_101011000011.half false false

private def pw661 := cornerPower qLo qHi (33140761/33554432:ℚ) (9805305954690,9805305954695) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (23703577/33554432:ℚ) (5764638725288,5764638725312) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (27152359/33554432:ℚ) (7149486714431,7149486714450) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (30519321/33554432:ℚ) (8604767301984,8604767301996) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw540,pw430,![pw661,pw662,pw663,pw664]⟩

private def pw665 := cornerPower qLo qHi (16770097/16777216:ℚ) (9993275435199,9993275435202) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (11527217/16777216:ℚ) (5516433158107,5516433158132) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (13376463/16777216:ℚ) (6983507483145,6983507483165) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (14935089/16777216:ℚ) (8316493373638,8316493373651) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw540,pw413,![pw665,pw666,pw667,pw668]⟩

private def gap99Cap : ℚ := cornerBlendUpper qHi (25/32:ℚ) (51/64:ℚ) pw44.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((25/32:ℚ):ℝ) ((51/64:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap100Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw31.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000110 : Fin 3 → ℚ := ![(2203/65536:ℚ), (58373/262144:ℚ), (-3157643/4194304:ℚ)]

private def mixed_1010110000110 : ℚ := (159/8192:ℚ)

private def form_1010110000110 : CornerBilinear := cornerBilinearOf 2 shift_1010110000110 mixed_1010110000110

private theorem check_1010110000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000110) (cross:=mixed_1010110000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000110) (ps:=profiles) box_1010110000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt148 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw429,pw55,pw78] (by decide +kernel) (gx:=gap99Cap) (gy:=gap100Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) hp (by decide +kernel) hx hy)

private def box_1010110000111 : RayRectangle := box_101011000011.half false true

private theorem check_1010110000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010110000111) (main:=2) ![(364581/524288:ℚ), (575753/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (310803/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000011 :=
  adaptiveCornerCheck_split box_101011000011 false check_1010110000110 check_1010110000111

private theorem check_10101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100001 :=
  adaptiveCornerCheck_split box_10101100001 true check_101011000010 check_101011000011

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_split box_1010110000 false check_10101100000 check_10101100001

private def box_1010110001 : RayRectangle := box_101011000.half true true

private def box_10101100010 : RayRectangle := box_1010110001.half false false

private def box_101011000100 : RayRectangle := box_10101100010.half true false

private def box_1010110001000 : RayRectangle := box_101011000100.half false false

private def pw669 := cornerPower qLo qHi (49/64:ℚ) (6548922897766,6548922897788) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (33026549/33554432:ℚ) (9751801343127,9751801343131) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (22540789/33554432:ℚ) (5322907830410,5322907830436) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (26217995/33554432:ℚ) (6763486224563,6763486224584) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (30405109/33554432:ℚ) (8553785036756,8553785036768) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw669,pw413,![pw670,pw671,pw672,pw673]⟩

private def pw674 := cornerPower qLo qHi (33428269/33554432:ℚ) (9940471766458,9940471766461) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (21893933/33554432:ℚ) (5082841579347,5082841579373) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (25816275/33554432:ℚ) (6599970789782,6599970789804) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (29758253/33554432:ℚ) (8267156450657,8267156450671) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw669,pw439,![pw674,pw675,pw676,pw677]⟩

private def gap101Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (49/64:ℚ) pw18.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((49/64:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110001000 : Fin 3 → ℚ := ![(4729/131072:ℚ), (113405/524288:ℚ), (-12705559/16777216:ℚ)]

private def mixed_1010110001000 : ℚ := (187/8192:ℚ)

private def form_1010110001000 : CornerBilinear := cornerBilinearOf 2 shift_1010110001000 mixed_1010110001000

private theorem check_1010110001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110001000) (cross:=mixed_1010110001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110001000) (ps:=profiles) box_1010110001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt100 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw31,pw55,pw78] (by decide +kernel) (gx:=gap101Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_1010110001001 : RayRectangle := box_101011000100.half false true

private theorem check_1010110001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010110001001) (main:=2) ![(42747/65536:ℚ), (267227/524288:ℚ), (1:ℚ)] ![(709335/1048576:ℚ), (18105/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000100 :=
  adaptiveCornerCheck_split box_101011000100 false check_1010110001000 check_1010110001001

private def box_101011000101 : RayRectangle := box_10101100010.half true true

private theorem check_101011000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011000101) (main:=2) ![(165439/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(709335/1048576:ℚ), (134555/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100010 :=
  adaptiveCornerCheck_split box_10101100010 true check_101011000100 check_101011000101

private def box_10101100011 : RayRectangle := box_1010110001.half false true

private theorem check_10101100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101100011) (main:=2) ![(706421/1048576:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (18105/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_split box_1010110001 false check_10101100010 check_10101100011

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011001) (main:=2) ![(188043/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101101) (main:=2) ![(165439/262144:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010111) (main:=2) ![(423431/524288:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half false false

private def box_10110000 : RayRectangle := box_1011000.half true false

private def box_101100000 : RayRectangle := box_10110000.half false false

private def box_1011000000 : RayRectangle := box_101100000.half true false

private def pw678 := cornerPower qLo qHi (15991323/16777216:ℚ) (9267797010971,9267797010979) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (6554139/16777216:ℚ) (2254299287821,2254299287847) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (9174501/16777216:ℚ) (3841687034334,3841687034361) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (14942747/16777216:ℚ) (8323253143433,8323253143446) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw7,pw299,![pw678,pw679,pw680,pw681]⟩

private def pw682 := cornerPower qLo qHi (4019183/4194304:ℚ) (9346373413543,9346373413550) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (1922031/4194304:ℚ) (2903066436209,2903066436236) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (2534417/4194304:ℚ) (4500274460206,4500274460234) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (3757039/4194304:ℚ) (8398781518637,8398781518650) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw457,pw7,![pw682,pw683,pw684,pw685]⟩

private def pw686 := cornerPower qLo qHi (16498085/16777216:ℚ) (9737587967153,9737587967158) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (7060901/16777216:ℚ) (2536742314838,2536742314864) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (9716315/16777216:ℚ) (4207439446839,4207439446866) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (14400933/16777216:ℚ) (7850017059552,7850017059567) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw457,pw299,![pw686,pw687,pw688,pw689]⟩

private def gap102Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap102 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap102Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap103Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw45.cert.values.hi

private theorem gap103 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap103Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000000 : Fin 3 → ℚ := ![(16085/262144:ℚ), (84107/524288:ℚ), (-3314943/4194304:ℚ)]

private def mixed_1011000000 : ℚ := (523/8192:ℚ)

private def form_1011000000 : CornerBilinear := cornerBilinearOf 2 shift_1011000000 mixed_1011000000

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000000) (cross:=mixed_1011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000000) (ps:=profiles) box_1011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt155 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw168,pw87,pw78] (by decide +kernel) (gx:=gap102Cap) (gy:=gap103Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) hp (by decide +kernel) hx hy)

private def box_1011000001 : RayRectangle := box_101100000.half true true

private def box_10110000010 : RayRectangle := box_1011000001.half false false

private def pw690 := cornerPower qLo qHi (8122299/8388608:ℚ) (9501522592757,9501522592763) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (3403707/8388608:ℚ) (2393924138996,2393924139022) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (4722757/8388608:ℚ) (4023100582045,4023100582073) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (7335867/8388608:ℚ) (8085264623110,8085264623125) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw467,pw299,![pw690,pw691,pw692,pw693]⟩

private def pw694 := cornerPower qLo qHi (4168313/4194304:ℚ) (9901962200139,9901962200143) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (1546873/4194304:ℚ) (2057718351313,2057718351338) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (2254215/4194304:ℚ) (3737590953582,3737590953609) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (3512953/4194304:ℚ) (7550532758002,7550532758019) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw467,pw277,![pw694,pw695,pw696,pw697]⟩

private def gap104Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (17/32:ℚ) pw16.cert.values.hi

private theorem gap104 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap104Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap105Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw286.cert.values.hi

private theorem gap105 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap105Cap:ℝ) :=
  momentBlendGap_rational_separated pw286 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000010 : Fin 3 → ℚ := ![(18053/262144:ℚ), (36665/262144:ℚ), (-6707021/8388608:ℚ)]

private def mixed_10110000010 : ℚ := (41/512:ℚ)

private def form_10110000010 : CornerBilinear := cornerBilinearOf 2 shift_10110000010 mixed_10110000010

private theorem check_10110000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000010) (cross:=mixed_10110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000010) (ps:=profiles) box_10110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt64 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw326,pw17,pw93] (by decide +kernel) (gx:=gap104Cap) (gy:=gap105Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) hp (by decide +kernel) hx hy)

private def box_10110000011 : RayRectangle := box_1011000001.half false true

private def box_101100000110 : RayRectangle := box_10110000011.half true false

private def pw698 := cornerPower qLo qHi (16458105/16777216:ℚ) (9700213792589,9700213792594) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (6496633/16777216:ℚ) (2223030518739,2223030518765) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (9232007/16777216:ℚ) (3879922505634,3879922505662) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (14360953/16777216:ℚ) (7815503573257,7815503573273) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw467,pw308,![pw698,pw699,pw700,pw701]⟩

private def pw702 := cornerPower qLo qHi (16711003/16777216:ℚ) (9937520076680,9937520076684) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (6749531/16777216:ℚ) (2361741952086,2361741952112) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (9503397/16777216:ℚ) (4062246129648,4062246129676) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (14089563/16777216:ℚ) (7582708880833,7582708880850) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw457,pw308,![pw702,pw703,pw704,pw705]⟩

private def gap106Cap : ℚ := cornerBlendUpper qHi (17/32:ℚ) (9/16:ℚ) pw32.cert.values.hi

private theorem gap106 : MomentBlendGap criticalQ ((17/32:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap106Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap107Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw326.cert.values.hi

private theorem gap107 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap107Cap:ℝ) :=
  momentBlendGap_rational_separated pw326 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100000110 : Fin 3 → ℚ := ![(16903/262144:ℚ), (1207/8192:ℚ), (-6675991/8388608:ℚ)]

private def mixed_101100000110 : ℚ := (589/8192:ℚ)

private def form_101100000110 : CornerBilinear := cornerBilinearOf 2 shift_101100000110 mixed_101100000110

private theorem check_101100000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000110) (cross:=mixed_101100000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000110) (ps:=profiles) box_101100000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt160 pt157 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw45,pw17,pw76] (by decide +kernel) (gx:=gap106Cap) (gy:=gap107Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) hp (by decide +kernel) hx hy)

private def box_101100000111 : RayRectangle := box_10110000011.half true true

private theorem check_101100000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100000111) (main:=2) ![(190567/524288:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(421659/1048576:ℚ), (125939/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000011 :=
  adaptiveCornerCheck_split box_10110000011 true check_101100000110 check_101100000111

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_split box_1011000001 false check_10110000010 check_10110000011

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private def box_1011000010 : RayRectangle := box_101100001.half true false

private def box_10110000100 : RayRectangle := box_1011000010.half false false

private def pw706 := cornerPower qLo qHi (32662759/33554432:ℚ) (9582099005879,9582099005885) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (15885543/33554432:ℚ) (3056939698163,3056939698190) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (20814617/33554432:ℚ) (4691461434126,4691461434153) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (29517031/33554432:ℚ) (8161193854167,8161193854181) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw480,pw7,![pw706,pw707,pw708,pw709]⟩

private def pw710 := cornerPower qLo qHi (33503537/33554432:ℚ) (9975970127398,9975970127401) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (14629169/33554432:ℚ) (2682706106473,2682706106500) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (19973839/33554432:ℚ) (4394671513774,4394671513801) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (28260657/33554432:ℚ) (7617511011975,7617511011992) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw480,pw299,![pw710,pw711,pw712,pw713]⟩

private def gap108Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (19/32:ℚ) pw466.cert.values.hi

private theorem gap108 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((19/32:ℚ):ℝ) (gap108Cap:ℝ) :=
  momentBlendGap_rational_separated pw466 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000100 : Fin 3 → ℚ := ![(30417/524288:ℚ), (85583/524288:ℚ), (-6614109/8388608:ℚ)]

private def mixed_10110000100 : ℚ := (241/4096:ℚ)

private def form_10110000100 : CornerBilinear := cornerBilinearOf 2 shift_10110000100 mixed_10110000100

private theorem check_10110000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000100) (cross:=mixed_10110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000100) (ps:=profiles) box_10110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt156 pt157 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw16,pw87,pw93] (by decide +kernel) (gx:=gap108Cap) (gy:=gap103Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap108) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) hp (by decide +kernel) hx hy)

private def box_10110000101 : RayRectangle := box_1011000010.half false true

private theorem check_10110000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000101 :=
  adaptiveCornerCheck_omitted (r:=box_10110000101) (main:=2) ![⟨(4560896427484,4560896427511),
    (7371682281898,7371682281942),
    (7596218781107,7596218781148)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000010 :=
  adaptiveCornerCheck_split box_1011000010 false check_10110000100 check_10110000101

private def box_1011000011 : RayRectangle := box_101100001.half true true

private theorem check_1011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1011000011) (main:=2) ![(208817/524288:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (283237/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_split box_101100001 true check_1011000010 check_1011000011

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 false check_101100000 check_101100001

private def box_10110001 : RayRectangle := box_1011000.half true true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10110001) (main:=2) ![(345901/1048576:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 true check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half false true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1011001) (main:=2) ![(494319/1048576:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 false check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half false true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101101) (main:=2) ![(165439/262144:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(1:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half true true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10111) (main:=2) ![(345901/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(1:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw714 := cornerPower qLo qHi (8074317/8388608:ℚ) (9412712990495,9412712990502) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (576435/8388608:ℚ) (143477701348,143477701356) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (314291/8388608:ℚ) (54862567469,54862567474) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (7812173/8388608:ℚ) (8932973653834,8932973653844) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw3,pw117,![pw714,pw715,pw716,pw717]⟩

private def pw718 := cornerPower qLo qHi (33067909/33554432:ℚ) (9771164679448,9771164679453) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (1535099/33554432:ℚ) (75294426993,75294426999) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (30970757/33554432:ℚ) (8807372452982,8807372452992) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw117,pw117,![pw718,pw719,pw719,pw720]⟩

private def shift_110000000000 : Fin 3 → ℚ := ![(-2669/65536:ℚ), (116979/524288:ℚ), (-15112743/16777216:ℚ)]

private def mixed_110000000000 : ℚ := (-225001/16384:ℚ)

private def form_110000000000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000 mixed_110000000000

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000) (cross:=mixed_110000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000) (ps:=profiles) box_110000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt164 pt43 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw104,pw104,pw60] (by decide +kernel) (gx:=gap17Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def pw721 := cornerPower qLo qHi (16356769/16777216:ℚ) (9605720551498,9605720551504) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (944735/16777216:ℚ) (104648299373,104648299379) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (682591/16777216:ℚ) (62519514094,62519514099) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (15570337/16777216:ℚ) (8884081427058,8884081427068) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw201,pw117,![pw721,pw722,pw723,pw724]⟩

private def pw725 := cornerPower qLo qHi (2071733/2097152:ℚ) (9808573263446,9808573263450) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (156491/2097152:ℚ) (163502540839,163502540847) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (58187/2097152:ℚ) (34081926079,34081926083) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (1907893/2097152:ℚ) (8607880867871,8607880867882) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw201,pw102,![pw725,pw726,pw727,pw728]⟩

private def gap109Cap : ℚ := 4*(pw226.cert.values.hi)

private theorem gap109 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap109Cap:ℝ) :=
  momentBlendGap_rational_uniform pw226 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000010 : Fin 3 → ℚ := ![(-230277/262144:ℚ), (13947/524288:ℚ), (-15009711/16777216:ℚ)]

private def mixed_1100000000010 : ℚ := (76151/8192:ℚ)

private def form_1100000000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000010 mixed_1100000000010

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010) (cross:=mixed_1100000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010) (ps:=profiles) box_1100000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt25 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw104,pw118,pw78] (by decide +kernel) (gx:=gap109Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap109) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def pw729 := cornerPower qLo qHi (16735757/16777216:ℚ) (9960861533580,9960861533583) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (1090035/16777216:ℚ) (131282424666,131282424673) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (565747/16777216:ℚ) (46428050605,46428050610) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (15162893/16777216:ℚ) (8518442456182,8518442456195) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw117,pw102,![pw729,pw730,pw731,pw732]⟩

private def gap110Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw227.cert.values.hi

private theorem gap110 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap110Cap:ℝ) :=
  momentBlendGap_rational_separated pw227 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000011 : Fin 3 → ℚ := ![(-30703/65536:ℚ), (59513/524288:ℚ), (-1889647/2097152:ℚ)]

private def mixed_1100000000011 : ℚ := (30585/8192:ℚ)

private def form_1100000000011 : CornerBilinear := cornerBilinearOf 2 shift_1100000000011 mixed_1100000000011

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000011) (cross:=mixed_1100000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000011) (ps:=profiles) box_1100000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt166 pt167 pt165 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw104,pw118,pw78] (by decide +kernel) (gx:=gap110Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap110) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def pw733 := cornerPower qLo qHi (32673049/33554432:ℚ) (9586884008358,9586884008364) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (1405671/33554432:ℚ) (65483778633,65483778638) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (1929959/33554432:ℚ) (108224762140,108224762147) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (31100185/33554432:ℚ) (8865780404830,8865780404840) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw117,pw201,![pw733,pw734,pw735,pw736]⟩

private def pw737 := cornerPower qLo qHi (33349761/33554432:ℚ) (9903495122328,9903495122331) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (728959/33554432:ℚ) (23127740297,23127740301) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (2301823/33554432:ℚ) (143091573835,143091573842) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (30728321/33554432:ℚ) (8698350464842,8698350464853) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw102,pw201,![pw737,pw738,pw739,pw740]⟩

private def shift_1100000000100 : Fin 3 → ℚ := ![(-47777/262144:ℚ), (20391/65536:ℚ), (-15038541/16777216:ℚ)]

private def mixed_1100000000100 : ℚ := (-28435/4096:ℚ)

private def form_1100000000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100 mixed_1100000000100

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100) (cross:=mixed_1100000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100) (ps:=profiles) box_1100000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt169 pt44 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw104,pw78] (by decide +kernel) (gx:=gap18Cap) (gy:=gap109Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap109) hp (by decide +kernel) hx hy)

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def box_11000000001010 : RayRectangle := box_1100000000101.half false false

private def pw741 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (33108553/33554432:ℚ) (9790206615549,9790206615553) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (970167/33554432:ℚ) (36382775706,36382775710) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (2018743/33554432:ℚ) (116221274728,116221274735) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (31011401/33554432:ℚ) (8825698829733,8825698829744) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw741,pw201,![pw742,pw743,pw744,pw745]⟩

private def pw746 := cornerPower qLo qHi (33348235/33554432:ℚ) (9902776892431,9902776892435) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (1254773/33554432:ℚ) (54697279576,54697279581) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (1779061/33554432:ℚ) (95123261963,95123261969) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (30726795/33554432:ℚ) (8697665820083,8697665820094) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw741,pw117,![pw746,pw747,pw748,pw749]⟩

private def gap111Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw119.cert.values.hi

private theorem gap111 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap111Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010 : Fin 3 → ℚ := ![(-164269/131072:ℚ), (-6923/4096:ℚ), (-14319609/16777216:ℚ)]

private def mixed_11000000001010 : ℚ := (77589/2048:ℚ)

private def form_11000000001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010 mixed_11000000001010

private theorem check_11000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010) (cross:=mixed_11000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010) (ps:=profiles) box_11000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt169 pt165 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw118,pw78] (by decide +kernel) (gx:=gap111Cap) (gy:=gap110Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap111) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap110) hp (by decide +kernel) hx hy)

private def box_11000000001011 : RayRectangle := box_1100000000101.half false true

private def box_110000000010110 : RayRectangle := box_11000000001011.half true false

private def pw750 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (33230907/33554432:ℚ) (9847612676270,9847612676274) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (1109957/33554432:ℚ) (45035209995,45035210000) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (1896389/33554432:ℚ) (105256321178,105256321184) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (30871611/33554432:ℚ) (8762726538404,8762726538415) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw741,pw750,![pw751,pw752,pw753,pw754]⟩

private def pw755 := cornerPower qLo qHi (2092675/2097152:ℚ) (9966185354141,9966185354145) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (53629/2097152:ℚ) (29948482716,29948482720) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (135549/2097152:ℚ) (130206859739,130206859745) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (1912451/2097152:ℚ) (8640497476332,8640497476344) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw102,pw750,![pw755,pw756,pw757,pw758]⟩

private def pw759 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap112Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw759.cert.values.hi

private theorem gap112 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap112Cap:ℝ) :=
  momentBlendGap_rational_separated pw759 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap113Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw227.cert.values.hi

private theorem gap113 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap113Cap:ℝ) :=
  momentBlendGap_rational_separated pw227 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010110 : Fin 3 → ℚ := ![(21153/131072:ℚ), (40773/131072:ℚ), (-15427115/16777216:ℚ)]

private def mixed_110000000010110 : ℚ := (-10685/2048:ℚ)

private def form_110000000010110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010110 mixed_110000000010110

private theorem check_110000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010110) (cross:=mixed_110000000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010110) (ps:=profiles) box_110000000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt173 pt170 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw104,pw78] (by decide +kernel) (gx:=gap112Cap) (gy:=gap113Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap112) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap113) hp (by decide +kernel) hx hy)

private def box_110000000010111 : RayRectangle := box_11000000001011.half true true

private def box_1100000000101110 : RayRectangle := box_110000000010111.half false false

private def pw760 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (65155/65536:ℚ) (9908013445673,9908013445676) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (1917/65536:ℚ) (37058930137,37058930142) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (3965/65536:ℚ) (117257451724,117257451730) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (60035/65536:ℚ) (8702657542778,8702657542789) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw760,pw750,![pw761,pw762,pw763,pw764]⟩

private def pw765 := cornerPower qLo qHi (8370395/8388608:ℚ) (9965609806359,9965609806362) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (280357/8388608:ℚ) (45775113698,45775113703) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (476965/8388608:ℚ) (106267220851,106267220857) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (7649499/8388608:ℚ) (8639951464309,8639951464320) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw760,pw117,![pw765,pw766,pw767,pw768]⟩

private def gap114Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw759.cert.values.hi

private theorem gap114 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap114Cap:ℝ) :=
  momentBlendGap_rational_separated pw759 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw769 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap115Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw769.cert.values.hi

private theorem gap115 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap115Cap:ℝ) :=
  momentBlendGap_rational_separated pw769 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101110 : Fin 3 → ℚ := ![(17295/131072:ℚ), (5387/16384:ℚ), (-15419045/16777216:ℚ)]

private def mixed_1100000000101110 : ℚ := (-1223/256:ℚ)

private def form_1100000000101110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101110 mixed_1100000000101110

private theorem check_1100000000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101110) (cross:=mixed_1100000000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101110) (ps:=profiles) box_1100000000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt173 pt172 pt175 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw118,pw78] (by decide +kernel) (gx:=gap114Cap) (gy:=gap115Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap114) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap115) hp (by decide +kernel) hx hy)

private def box_1100000000101111 : RayRectangle := box_110000000010111.half false true

private theorem check_1100000000101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000101111) (main:=2) ![(2507/262144:ℚ), (323/131072:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010111 :=
  adaptiveCornerCheck_split box_110000000010111 false check_1100000000101110 check_1100000000101111

private theorem check_11000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011 :=
  adaptiveCornerCheck_split box_11000000001011 true check_110000000010110 check_110000000010111

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_split box_1100000000101 false check_11000000001010 check_11000000001011

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def box_1100000000110 : RayRectangle := box_110000000011.half false false

private def box_11000000001100 : RayRectangle := box_1100000000110.half true false

private def box_110000000011000 : RayRectangle := box_11000000001100.half false false

private def pw770 := cornerPower qLo qHi (33277843/33554432:ℚ) (9869666970698,9869666970702) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (1849453/33554432:ℚ) (101157305228,101157305234) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (1325165/33554432:ℚ) (59639903615,59639903620) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (30656403/33554432:ℚ) (8666105851389,8666105851401) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw117,pw741,![pw770,pw771,pw772,pw773]⟩

private def pw774 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (33210297/33554432:ℚ) (9837934200822,9837934200826) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (1392711/33554432:ℚ) (64529445881,64529445886) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (1654855/33554432:ℚ) (84814469140,84814469146) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (30851001/33554432:ℚ) (8753456273776,8753456273787) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw774,pw117,![pw775,pw776,pw777,pw778]⟩

private def pw779 := cornerPower qLo qHi (8356377/8388608:ℚ) (9939170494669,9939170494673) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (425447/8388608:ℚ) (88658448461,88658448467) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (359911/8388608:ℚ) (68009887072,68009887078) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (7635481/8388608:ℚ) (8614870140115,8614870140126) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw774,pw741,![pw779,pw780,pw781,pw782]⟩

private def gap116Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw119.cert.values.hi

private theorem gap116 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap116Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000011000 : Fin 3 → ℚ := ![(-381/65536:ℚ), (36659/131072:ℚ), (-15343489/16777216:ℚ)]

private def mixed_110000000011000 : ℚ := (-5277/2048:ℚ)

private def form_110000000011000 : CornerBilinear := cornerBilinearOf 2 shift_110000000011000 mixed_110000000011000

private theorem check_110000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011000) (cross:=mixed_110000000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011000) (ps:=profiles) box_110000000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt177 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw118,pw78] (by decide +kernel) (gx:=gap116Cap) (gy:=gap111Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap116) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap111) hp (by decide +kernel) hx hy)

private def box_110000000011001 : RayRectangle := box_11000000001100.half false true

private def box_1100000000110010 : RayRectangle := box_110000000011001.half true false

private def pw783 := cornerPower qLo qHi (33318423/33554432:ℚ) (9888749379975,9888749379979) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (1546729/33554432:ℚ) (76200546365,76200546371) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (30696983/33554432:ℚ) (8684294561639,8684294561650) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw774,pw774,![pw783,pw784,pw784,pw785]⟩

private def pw786 := cornerPower qLo qHi (8365207/8388608:ℚ) (9955821712128,9955821712132) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (351081/8388608:ℚ) (65384349219,65384349224) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (416617/8388608:ℚ) (85759754719,85759754725) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (7644311/8388608:ℚ) (8630665840092,8630665840103) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw741,pw774,![pw786,pw787,pw788,pw789]⟩

private def pw790 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap117Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw790.cert.values.hi

private theorem gap117 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap117Cap:ℝ) :=
  momentBlendGap_rational_separated pw790 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000110010 : Fin 3 → ℚ := ![(5501/65536:ℚ), (45281/131072:ℚ), (-15400227/16777216:ℚ)]

private def mixed_1100000000110010 : ℚ := (-4467/1024:ℚ)

private def form_1100000000110010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000110010 mixed_1100000000110010

private theorem check_1100000000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000110010) (cross:=mixed_1100000000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000110010) (ps:=profiles) box_1100000000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt178 pt180 pt172 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw118,pw118,pw78] (by decide +kernel) (gx:=gap117Cap) (gy:=gap116Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap117) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap116) hp (by decide +kernel) hx hy)

private def box_1100000000110011 : RayRectangle := box_110000000011001.half true true

private theorem check_1100000000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000110011) (main:=2) ![(5853/1048576:ℚ), (5853/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011001 :=
  adaptiveCornerCheck_split box_110000000011001 true check_1100000000110010 check_1100000000110011

private theorem check_11000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001100 :=
  adaptiveCornerCheck_split box_11000000001100 false check_110000000011000 check_110000000011001

private def box_11000000001101 : RayRectangle := box_1100000000110.half true true

private theorem check_11000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001101) (main:=2) ![(1/256:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110 :=
  adaptiveCornerCheck_split box_1100000000110 true check_11000000001100 check_11000000001101

private def box_1100000000111 : RayRectangle := box_110000000011.half false true

private theorem check_1100000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000111) (main:=2) ![(1959/262144:ℚ), (1/256:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_11000000010000 : RayRectangle := box_1100000001000.half false false

private def pw791 := cornerPower qLo qHi (16543843/16777216:ℚ) (9780428602948,9780428602952) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (1806237/16777216:ℚ) (292309692560,292309692570) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (233373/16777216:ℚ) (11409032152,11409032156) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (14970979/16777216:ℚ) (8348191231729,8348191231742) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw3,pw228,![pw791,pw792,pw793,pw794]⟩

private def pw795 := cornerPower qLo qHi (16489861/16777216:ℚ) (9729895659903,9729895659908) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (1335931/16777216:ℚ) (181229068455,181229068463) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (418427/16777216:ℚ) (28783679188,28783679192) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (15310213/16777216:ℚ) (8649992064629,8649992064641) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw226,pw102,![pw795,pw796,pw797,pw798]⟩

private def pw799 := cornerPower qLo qHi (33275379/33554432:ℚ) (9868508733203,9868508733207) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (3424781/33554432:ℚ) (268606541250,268606541259) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (541197/33554432:ℚ) (14425202332,14425202335) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (29867507/33554432:ℚ) (8315314726093,8315314726106) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw226,pw228,![pw799,pw800,pw801,pw802]⟩

private def gap118Cap : ℚ := 4*(pw245.cert.values.hi)

private theorem gap118 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap118Cap:ℝ) :=
  momentBlendGap_rational_uniform pw245 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000010000 : Fin 3 → ℚ := ![(-9881/131072:ℚ), (244211/524288:ℚ), (-15470239/16777216:ℚ)]

private def mixed_11000000010000 : ℚ := (-3895/1024:ℚ)

private def form_11000000010000 : CornerBilinear := cornerBilinearOf 2 shift_11000000010000 mixed_11000000010000

private theorem check_11000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000010000) (cross:=mixed_11000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000010000) (ps:=profiles) box_11000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt182 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw103,pw119,pw78] (by decide +kernel) (gx:=gap118Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap118) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11000000010001 : RayRectangle := box_1100000001000.half false true

private theorem check_11000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000010001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000010001) (main:=2) ![(445/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (24711/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001000 :=
  adaptiveCornerCheck_split box_1100000001000 false check_11000000010000 check_11000000010001

private def box_1100000001001 : RayRectangle := box_110000000100.half true true

private theorem check_1100000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000001001) (main:=2) ![(0:ℚ), (11877/524288:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000100 :=
  adaptiveCornerCheck_split box_110000000100 true check_1100000001000 check_1100000001001

private def box_110000000101 : RayRectangle := box_11000000010.half false true

private theorem check_110000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000101) (main:=2) ![(1351/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000010 :=
  adaptiveCornerCheck_split box_11000000010 false check_110000000100 check_110000000101

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private theorem check_11000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000011) (main:=2) ![(1/256:ℚ), (97/8192:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def box_11000000100 : RayRectangle := box_1100000010.half true false

private def box_110000001000 : RayRectangle := box_11000000100.half true false

private def box_1100000010000 : RayRectangle := box_110000001000.half false false

private def box_11000000100000 : RayRectangle := box_1100000010000.half true false

private def box_110000001000000 : RayRectangle := box_11000000100000.half false false

private def pw803 := cornerPower qLo qHi (33210557/33554432:ℚ) (9838056275191,9838056275195) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (606019/33554432:ℚ) (17258080246,17258080249) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (2441027/33554432:ℚ) (157047724039,157047724046) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (30851261/33554432:ℚ) (8753573197790,8753573197801) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw102,pw226,![pw803,pw804,pw805,pw806]⟩

private def pw807 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (16627527/16777216:ℚ) (9858956597928,9858956597932) (by decide +kernel)

private def pw809 := cornerPower qLo qHi (149689/16777216:ℚ) (5643802294,5643802297) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (1460409/16777216:ℚ) (208713627825,208713627833) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (15316807/16777216:ℚ) (8655897570585,8655897570596) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw807,pw3,![pw808,pw809,pw810,pw811]⟩

private def pw812 := cornerPower qLo qHi (33415847/33554432:ℚ) (9934617716594,9934617716598) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (400729/33554432:ℚ) (8959360334,8959360337) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (2760025/33554432:ℚ) (190798182137,190798182145) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (30532263/33554432:ℚ) (8610551438159,8610551438170) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw807,pw226,![pw812,pw813,pw814,pw815]⟩

private def gap119Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw118.cert.values.hi

private theorem gap119 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap119Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001000000 : Fin 3 → ℚ := ![(62531/262144:ℚ), (-167/16384:ℚ), (-15479773/16777216:ℚ)]

private def mixed_110000001000000 : ℚ := (-5677/2048:ℚ)

private def form_110000001000000 : CornerBilinear := cornerBilinearOf 2 shift_110000001000000 mixed_110000001000000

private theorem check_110000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000000) (cross:=mixed_110000001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000000) (ps:=profiles) box_110000001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt185 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw104,pw78] (by decide +kernel) (gx:=gap119Cap) (gy:=gap118Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap119) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap118) hp (by decide +kernel) hx hy)

private def box_110000001000001 : RayRectangle := box_11000000100000.half false true

private def box_1100000010000010 : RayRectangle := box_110000001000001.half true false

private def pw816 := cornerPower qLo qHi (33336553/33554432:ℚ) (9897279258304,9897279258308) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (348951/33554432:ℚ) (7195192725,7195192728) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (2839319/33554432:ℚ) (199558913206,199558913214) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (30584041/33554432:ℚ) (8633706798349,8633706798361) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw807,pw245,![pw816,pw817,pw818,pw819]⟩

private def pw820 := cornerPower qLo qHi (4187969/4194304:ℚ) (9976071593914,9976071593917) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (22719/4194304:ℚ) (2558856519,2558856523) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (399551/4194304:ℚ) (240776619711,240776619720) (by decide +kernel)

private def pw823 := cornerPower qLo qHi (3778369/4194304:ℚ) (8474482309779,8474482309791) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw228,pw245,![pw820,pw821,pw822,pw823]⟩

private def pw824 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def gap120Cap : ℚ := cornerBlendUpper qHi (5/64:ℚ) (3/32:ℚ) pw824.cert.values.hi

private theorem gap120 : MomentBlendGap criticalQ ((5/64:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap120Cap:ℝ) :=
  momentBlendGap_rational_separated pw824 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw825 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap121Cap : ℚ := 4*(pw825.cert.values.hi)

private theorem gap121 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap121Cap:ℝ) :=
  momentBlendGap_rational_uniform pw825 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000010000010 : Fin 3 → ℚ := ![(104743/262144:ℚ), (33027/65536:ℚ), (-15690833/16777216:ℚ)]

private def mixed_1100000010000010 : ℚ := (-4899/512:ℚ)

private def form_1100000010000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000010000010 mixed_1100000010000010

private theorem check_1100000010000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010000010) (cross:=mixed_1100000010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010000010) (ps:=profiles) box_1100000010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt186 pt188 pt51 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw103,pw78] (by decide +kernel) (gx:=gap120Cap) (gy:=gap121Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap120) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap121) hp (by decide +kernel) hx hy)

private def box_1100000010000011 : RayRectangle := box_110000001000001.half true true

private theorem check_1100000010000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000010000011) (main:=2) ![⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8584630565472,8584630565484),
    (9392736706477,9392736706490),
    (9511646768878,9511646768889)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000001 :=
  adaptiveCornerCheck_split box_110000001000001 true check_1100000010000010 check_1100000010000011

private theorem check_11000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100000 :=
  adaptiveCornerCheck_split box_11000000100000 false check_110000001000000 check_110000001000001

private def box_11000000100001 : RayRectangle := box_1100000010000.half true true

private def box_110000001000010 : RayRectangle := box_11000000100001.half false false

private def box_1100000010000100 : RayRectangle := box_110000001000010.half false false

private def pw826 := cornerPower qLo qHi (9/128:ℚ) (148795504765,148795504772) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (33316493/33554432:ℚ) (9887841505356,9887841505359) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (500083/33554432:ℚ) (12727310417,12727310420) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (2597235/33554432:ℚ) (173272012068,173272012075) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (30695053/33554432:ℚ) (8683429181016,8683429181027) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw826,pw226,![pw827,pw828,pw829,pw830]⟩

private def pw831 := cornerPower qLo qHi (33462077/33554432:ℚ) (9956410727459,9956410727462) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (616643/33554432:ℚ) (17740060318,17740060322) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (2451651/33554432:ℚ) (158132445598,158132445605) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (30578493/33554432:ℚ) (8631224609449,8631224609461) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw826,pw201,![pw831,pw832,pw833,pw834]⟩

private def gap122Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (9/128:ℚ) pw118.cert.values.hi

private theorem gap122 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((9/128:ℚ):ℝ) (gap122Cap:ℝ) :=
  momentBlendGap_rational_separated pw118 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap123Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw246.cert.values.hi

private theorem gap123 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap123Cap:ℝ) :=
  momentBlendGap_rational_separated pw246 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000010000100 : Fin 3 → ℚ := ![(7879/32768:ℚ), (10727/32768:ℚ), (-15497689/16777216:ℚ)]

private def mixed_1100000010000100 : ℚ := (-1595/256:ℚ)

private def form_1100000010000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000010000100 mixed_1100000010000100

private theorem check_1100000010000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010000100) (cross:=mixed_1100000010000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010000100) (ps:=profiles) box_1100000010000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt185 pt170 pt190 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw104,pw78] (by decide +kernel) (gx:=gap122Cap) (gy:=gap123Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap123) hp (by decide +kernel) hx hy)

private def box_1100000010000101 : RayRectangle := box_110000001000010.half false true

private def box_11000000100001010 : RayRectangle := box_1100000010000101.half true false

private def pw835 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (33390163/33554432:ℚ) (9922517791391,9922517791395) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (557485/33554432:ℚ) (15119337199,15119337202) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (2523565/33554432:ℚ) (165547084374,165547084381) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (30637651/33554432:ℚ) (8657705611910,8657705611922) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw826,pw835,![pw836,pw837,pw838,pw839]⟩

private def pw840 := cornerPower qLo qHi (4186635/4194304:ℚ) (9971035539018,9971035539021) (by decide +kernel)

private def pw841 := cornerPower qLo qHi (56821/4194304:ℚ) (10940840043,10940840046) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (335349/4194304:ℚ) (182405514482,182405514490) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (3809803/4194304:ℚ) (8586498737363,8586498737375) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw807,pw835,![pw840,pw841,pw842,pw843]⟩

private def pw844 := cornerPower (2-qHi) (2-qLo) (128/9:ℚ) (30097105556683,30097105557538) (by decide +kernel)

private def gap124Cap : ℚ := cornerBlendUpper qHi (9/128:ℚ) (5/64:ℚ) pw844.cert.values.hi

private theorem gap124 : MomentBlendGap criticalQ ((9/128:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap124Cap:ℝ) :=
  momentBlendGap_rational_separated pw844 (B:=(9/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap125Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw246.cert.values.hi

private theorem gap125 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap125Cap:ℝ) :=
  momentBlendGap_rational_separated pw246 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100001010 : Fin 3 → ℚ := ![(9711/32768:ℚ), (23933/65536:ℚ), (-15561885/16777216:ℚ)]

private def mixed_11000000100001010 : ℚ := (-3563/512:ℚ)

private def form_11000000100001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000100001010 mixed_11000000100001010

private theorem check_11000000100001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100001010) (cross:=mixed_11000000100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100001010) (ps:=profiles) box_11000000100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt190 pt192 pt187 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw104,pw78] (by decide +kernel) (gx:=gap124Cap) (gy:=gap125Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap124) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap125) hp (by decide +kernel) hx hy)

private def box_11000000100001011 : RayRectangle := box_1100000010000101.half true true

private theorem check_11000000100001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000100001011) (main:=2) ![(14991/1048576:ℚ), (213/262144:ℚ), (1:ℚ)] ![(18515/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000010000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000101 :=
  adaptiveCornerCheck_split box_1100000010000101 true check_11000000100001010 check_11000000100001011

private theorem check_110000001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000010 :=
  adaptiveCornerCheck_split box_110000001000010 false check_1100000010000100 check_1100000010000101

private def box_110000001000011 : RayRectangle := box_11000000100001.half false true

private theorem check_110000001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000001000011) (main:=2) ![(1109/65536:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001 :=
  adaptiveCornerCheck_split box_11000000100001 false check_110000001000010 check_110000001000011

private theorem check_1100000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000 :=
  adaptiveCornerCheck_split box_1100000010000 true check_11000000100000 check_11000000100001

private def box_1100000010001 : RayRectangle := box_110000001000.half false true

private theorem check_1100000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000010001) (main:=2) ![(11877/524288:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_split box_110000001000 false check_1100000010000 check_1100000010001

private def box_110000001001 : RayRectangle := box_11000000100.half true true

private def box_1100000010010 : RayRectangle := box_110000001001.half false false

private def box_11000000100100 : RayRectangle := box_1100000010010.half false false

private def box_110000001001000 : RayRectangle := box_11000000100100.half true false

private theorem check_110000001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001000 :=
  adaptiveCornerCheck_omitted (r:=box_110000001001000) (main:=2) ![⟨(148795504765,148795504772),
    (1975308641971,1975308642033),
    (2250731490695,2250731490759)⟩,⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8613909862781,8613909862792),
    (9392736706477,9392736706490),
    (9535302314482,9535302314493)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_110000001001001 : RayRectangle := box_11000000100100.half true true

private theorem check_110000001001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000001001001) (main:=2) ![(97/8192:ℚ), (323/131072:ℚ), (1:ℚ)] ![(18515/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100100 :=
  adaptiveCornerCheck_split box_11000000100100 true check_110000001001000 check_110000001001001

private def box_11000000100101 : RayRectangle := box_1100000010010.half false true

private theorem check_11000000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000100101) (main:=2) ![(1109/65536:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010010 :=
  adaptiveCornerCheck_split box_1100000010010 false check_11000000100100 check_11000000100101

private def box_1100000010011 : RayRectangle := box_110000001001.half false true

private theorem check_1100000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000010011) (main:=2) ![(11877/524288:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_split box_110000001001 false check_1100000010010 check_1100000010011

private theorem check_11000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 true check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half true true

private theorem check_11000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000101) (main:=2) ![(97/8192:ℚ), (1/256:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 true check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half true true

private theorem check_1100000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000011) (main:=2) ![(97/8192:ℚ), (97/8192:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000001) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100001) (main:=2) ![(4705/131072:ℚ), (0:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110001) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11001) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1101) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_111) (main:=2) ![(345901/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(1:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)], ![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (383/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(451/3200:ℚ), (1149/3200:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)], ![(3964786881/8388608000:ℚ), (612160819/1677721600:ℚ), (21297141/131072000:ℚ)], ![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)], ![(1984053293/4194304000:ℚ), (3163806569/8388608000:ℚ), (251338969/1677721600:ℚ)], ![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)], ![(203036449/419430400:ℚ), (122323079/335544320:ℚ), (253960409/1677721600:ℚ)], ![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ)], ![(406541103/838860800:ℚ), (76662553/209715200:ℚ), (25133897/167772160:ℚ)]]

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


end HlawkaLowerHigh16QuadraticMixedChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(1229/7920:ℚ), (13/36:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(1229/8000:ℚ), (143/400:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (5923/15840:ℚ), (1277/2640:ℚ), (0:ℚ)], ![(451/3200:ℚ), (5923/16000:ℚ), (3831/8000:ℚ), (1/100:ℚ)], ![(19/132:ℚ), (13/36:ℚ), (49/99:ℚ), (0:ℚ)], ![(57/400:ℚ), (143/400:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (383/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(451/3200:ℚ), (1149/3200:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1277/2640:ℚ), (13/36:ℚ), (1229/7920:ℚ)], ![(3964786881/8388608000:ℚ), (612160819/1677721600:ℚ), (21297141/131072000:ℚ)], ![(1277/2640:ℚ), (5923/15840:ℚ), (41/288:ℚ)], ![(1984053293/4194304000:ℚ), (3163806569/8388608000:ℚ), (251338969/1677721600:ℚ)], ![(49/99:ℚ), (13/36:ℚ), (19/132:ℚ)], ![(203036449/419430400:ℚ), (122323079/335544320:ℚ), (253960409/1677721600:ℚ)], ![(49/99:ℚ), (383/1056:ℚ), (41/288:ℚ)], ![(406541103/838860800:ℚ), (76662553/209715200:ℚ), (25133897/167772160:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh16QuadraticMixedChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

