-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:51:48.915837+00:00
-- url     : https://prove2.me/submissions/8116c14a-6998-4a40-904e-f464966c19b5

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

namespace HlawkaLowerHigh20QuadraticMixedChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)],![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)],![(3941827953/8388608000:ℚ), (797565953/2097152000:ℚ), (251303247/1677721600:ℚ)]⟩,
  ⟨![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)]⟩,
  ⟨![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(2002933437/4194304000:ℚ), (3126155031/8388608000:ℚ), (251317219/1677721600:ℚ)]⟩,
  ⟨![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)],![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)]⟩,
  ⟨![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)],![(2004147747/4194304000:ℚ), (1591162461/4194304000:ℚ), (4679639/32768000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (9538879/33554432:ℚ) (1362103752918,1362103752940) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (24015553/33554432:ℚ) (5885354486115,5885354486139) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (43093311/33554432:ℚ) (14866953429367,14866953429410) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (7589005/33554432:ℚ) (947989658697,947989658715) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (9188211/33554432:ℚ) (1283596686287,1283596686308) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (57920653/33554432:ℚ) (23755739199454,23755739199595) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (4912815/8388608:ℚ) (4282712507921,4282712507949) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3475793/8388608:ℚ) (2474778274939,2474778274965) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (718511/8388608:ℚ) (203441009509,203441009517) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (9107119/8388608:ℚ) (11391189396786,11391189396799) (by decide +kernel)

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

private def shift_000 : Fin 3 → ℚ := ![(-1723773/8388608:ℚ), (1108795/8388608:ℚ), (-12986425/16777216:ℚ)]

private def mixed_000 : ℚ := (-2497371/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (7968151/16777216:ℚ) (3072435796501,3072435796528) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (420457/16777216:ℚ) (29005323728,29005323733) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (24745367/16777216:ℚ) (18514008821969,18514008822048) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (7765579/16777216:ℚ) (2949558743639,2949558743667) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (9011637/16777216:ℚ) (3734160102476,3734160102504) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (24542795/16777216:ℚ) (18274366951587,18274366951664) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (22588999/33554432:ℚ) (5340963245021,5340963245047) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (5811783/33554432:ℚ) (621076874583,621076874597) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (10965433/33554432:ℚ) (1698812728729,1698812728752) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (39366215/33554432:ℚ) (12881155456265,12881155456290) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(3025367/8388608:ℚ), (1330767/8388608:ℚ), (-1608703/2097152:ℚ)]

private def mixed_0010 : ℚ := (80591/262144:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw35 := cornerPower qLo qHi (18882579/33554432:ℚ) (4020249085943,4020249085970) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2105363/33554432:ℚ) (124223792829,124223792836) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (6283245/33554432:ℚ) (702805798518,702805798533) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (44048403/33554432:ℚ) (15392575962974,15392575963022) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (399677/524288:ℚ) (6504218373682,6504218373704) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (124611/524288:ℚ) (1025562057315,1025562057334) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (6461/524288:ℚ) (9416258366,9416258370) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (530749/524288:ℚ) (10196023755606,10196023755611) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-433441/1048576:ℚ), (-322483/2097152:ℚ), (-3682545/4194304:ℚ)]

private def mixed_00110 : ℚ := (-2981791/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw49 := cornerPower qLo qHi (5995189/8388608:ℚ) (5871844443920,5871844443944) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (296267/8388608:ℚ) (49960175559,49960175564) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (10189493/8388608:ℚ) (13610377549391,13610377549422) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw49,pw50,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (6686505/8388608:ℚ) (6980650451255,6980650451275) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (395049/8388608:ℚ) (78830277146,78830277151) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (1702103/8388608:ℚ) (798160140915,798160140931) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (8783657/8388608:ℚ) (10756629681520,10756629681529) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw52,pw53,pw54,pw55]⟩

private def gap4Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(592549/1048576:ℚ), (37283/4194304:ℚ), (-14125825/16777216:ℚ)]

private def mixed_001110 : ℚ := (235289/262144:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw47,pw57,pw58] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def pw59 := cornerPower qLo qHi (16018713/16777216:ℚ) (9292969177771,9292969177778) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (758503/16777216:ℚ) (73892730933,73892730939) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw59,pw60,pw60,pw59]⟩

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_001111 : Fin 3 → ℚ := ![(-1131897/2097152:ℚ), (-548551/2097152:ℚ), (-7630105/8388608:ℚ)]

private def mixed_001111 : ℚ := (-1846417/524288:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 2 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw44,pw62,pw63] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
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

private def pw64 := cornerPower qLo qHi (3635787/8388608:ℚ) (2657747015831,2657747015858) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (8947125/8388608:ℚ) (11075639553674,11075639553684) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (7830091/8388608:ℚ) (8965469202542,8965469202552) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw64,pw65,pw64,pw66]⟩

private def pw67 := cornerPower qLo qHi (24683087/33554432:ℚ) (6146736394346,6146736394369) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (25648561/33554432:ℚ) (6532142632928,6532142632949) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (7905871/33554432:ℚ) (1011486931246,1011486931265) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw67,pw68,pw69,pw67]⟩

private def gap5Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-1723773/8388608:ℚ), (3329223/8388608:ℚ), (-12986425/16777216:ℚ)]

private def mixed_0100 : ℚ := (-13779/2097152:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt12 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw71,pw46,pw72] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def pw73 := cornerPower qLo qHi (9993719/16777216:ℚ) (4399414777855,4399414777883) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (23560713/16777216:ℚ) (17129003377616,17129003377681) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw73,pw74,pw73,pw73]⟩

private def pw75 := cornerPower qLo qHi (29559397/33554432:ℚ) (8179767609414,8179767609428) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (37549467/33554432:ℚ) (11951752084064,11951752084082) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (12782181/33554432:ℚ) (2166062610384,2166062610409) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw75,pw76,pw77,pw77]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-2319311/8388608:ℚ), (2040139/4194304:ℚ), (-1717185/2097152:ℚ)]

private def mixed_0101 : ℚ := (141995/1048576:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 2 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw79,pw80,pw81] (by decide +kernel) (gx:=gap0Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw82 := cornerPower qLo qHi (21959339/33554432:ℚ) (5106929455934,5106929455960) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (19983701/33554432:ℚ) (4398111142535,4398111142562) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (5182123/33554432:ℚ) (517859054622,517859054636) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (30347947/33554432:ℚ) (8528310913745,8528310913757) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (6925329/8388608:ℚ) (7379937434066,7379937434084) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (3560431/8388608:ℚ) (2570970208035,2570970208061) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (633873/8388608:ℚ) (166788899050,166788899058) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw86,pw87,pw88,pw86]⟩

private def gap7Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-433441/1048576:ℚ), (2258407/4194304:ℚ), (-3682545/4194304:ℚ)]

private def mixed_011000 : ℚ := (186091/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt16 pt8 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw80,pw90,pw71] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw91 := cornerPower qLo qHi (29924133/33554432:ℚ) (8340315605619,8340315605632) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (20407515/33554432:ℚ) (4546862984128,4546862984155) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (4758309/33554432:ℚ) (452356326700,452356326712) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (21535525/33554432:ℚ) (4951594293629,4951594293656) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw91,pw92,pw93,pw94]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011001 : Fin 3 → ℚ := ![(-512151/1048576:ℚ), (1236209/2097152:ℚ), (-14944191/16777216:ℚ)]

private def mixed_011001 : ℚ := (500931/1048576:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt13 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw45,pw44,pw78] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw95 := cornerPower qLo qHi (29209931/33554432:ℚ) (8027024190059,8027024190074) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (4344501/33554432:ℚ) (391610617418,391610617429) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (150197/33554432:ℚ) (1891396604,1891396607) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (33404235/33554432:ℚ) (9929146542174,9929146542178) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (15311901/16777216:ℚ) (8651503675180,8651503675191) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (5659619/16777216:ℚ) (1786505541111,1786505541135) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (631837/16777216:ℚ) (55313530531,55313530536) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (13214749/16777216:ℚ) (6850168243593,6850168243614) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw104.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw106 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(-1533451/2097152:ℚ), (1744275/2097152:ℚ), (-8031659/8388608:ℚ)]

private def mixed_0110100 : ℚ := (708117/524288:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw46,pw105,pw106] (by decide +kernel) (gx:=gap9Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw107 := cornerPower qLo qHi (29765679/33554432:ℚ) (8270426500382,8270426500396) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (7983057/33554432:ℚ) (1027183502229,1027183502247) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (405551/33554432:ℚ) (9130833315,9130833318) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw107,pw108,pw109,pw107]⟩

private def pw110 := cornerPower qLo qHi (1922795/2097152:ℚ) (8714686886262,8714686886273) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (174357/2097152:ℚ) (194061118654,194061118662) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (43285/2097152:ℚ) (21324291232,21324291236) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (2053867/2097152:ℚ) (9674845903224,9674845903229) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw103,pw3,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (1969171/2097152:ℚ) (9050172526575,9050172526584) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (390125/2097152:ℚ) (695507758098,695507758114) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (3091/2097152:ℚ) (325184394,325184397) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1838099/2097152:ℚ) (8114157739205,8114157739219) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw103,pw43,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw119 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw119.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw103.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw103 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw120 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw121 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_011010100 : Fin 3 → ℚ := ![(-506213/1048576:ℚ), (292217/524288:ℚ), (-15542293/16777216:ℚ)]

private def mixed_011010100 : ℚ := (-46567/32768:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw44,pw120,pw121] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def pw122 := cornerPower qLo qHi (31271513/33554432:ℚ) (8943315798731,8943315798741) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (4380071/33554432:ℚ) (396704570978,396704570989) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (185767/33554432:ℚ) (2649026049,2649026052) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw103,pw103,![pw122,pw123,pw124,pw122]⟩

private def pw125 := cornerPower qLo qHi (16469113/16777216:ℚ) (9710499018448,9710499018453) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1356679/16777216:ℚ) (185710359585,185710359592) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (308103/16777216:ℚ) (17720138376,17720138379) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15420537/16777216:ℚ) (8748992456137,8748992456148) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw103,![pw125,pw126,pw127,pw128]⟩

private def gap12Cap : ℚ := 4*(pw118.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw118 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := 4*(pw118.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw118 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010 : Fin 3 → ℚ := ![(-112065/524288:ℚ), (2309/16384:ℚ), (-7630105/8388608:ℚ)]

private def mixed_0110101010 : ℚ := (-394007/65536:ℚ)

private def form_0110101010 : CornerBilinear := cornerBilinearOf 2 shift_0110101010 mixed_0110101010

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010) (cross:=mixed_0110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010) (ps:=profiles) box_0110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt11 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw90,pw119,pw121] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw129 := cornerPower qLo qHi (32187677/33554432:ℚ) (9362140833238,9362140833245) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (3463907/33554432:ℚ) (273486483521,273486483531) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (318179/33554432:ℚ) (6215794289,6215794292) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (31139101/33554432:ℚ) (8883370171259,8883370171269) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw118,pw103,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (32492103/33554432:ℚ) (9502870095413,9502870095419) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (5256633/33554432:ℚ) (529710091645,529710091659) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (13753/33554432:ℚ) (42773361,42773364) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (29346375/33554432:ℚ) (8086534201160,8086534201175) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw118,pw43,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw120.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw119.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010110 : Fin 3 → ℚ := ![(-322673/524288:ℚ), (674947/1048576:ℚ), (-3988249/4194304:ℚ)]

private def mixed_01101010110 : ℚ := (-69203/32768:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw47,pw120,pw81] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private def box_011010101110 : RayRectangle := box_01101010111.half false false

private def pw138 := cornerPower qLo qHi (16286271/16777216:ℚ) (9540184530275,9540184530281) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1539521/16777216:ℚ) (226915450503,226915450512) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (228801/16777216:ℚ) (11056806552,11056806555) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (15499839/16777216:ℚ) (8820411487152,8820411487162) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw137,pw103,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (16480899/16777216:ℚ) (9721515620253,9721515620258) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (2393469/16777216:ℚ) (456677643867,456677643880) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (34173/16777216:ℚ) (543009715,543009718) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (14645891/16777216:ℚ) (8062704011934,8062704011948) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw137,pw43,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw147 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw147.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101110 : Fin 3 → ℚ := ![(-37891/262144:ℚ), (287245/524288:ℚ), (-15706105/16777216:ℚ)]

private def mixed_011010101110 : ℚ := (-42415/8192:ℚ)

private def form_011010101110 : CornerBilinear := cornerBilinearOf 2 shift_011010101110 mixed_011010101110

private theorem check_011010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101110) (cross:=mixed_011010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101110) (ps:=profiles) box_011010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw47,pw120,pw81] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_011010101111 : RayRectangle := box_01101010111.half false true

private def pw148 := cornerPower qLo qHi (8350805/8388608:ℚ) (9928668362002,9928668362006) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (1086379/8388608:ℚ) (391755637873,391755637885) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (37803/8388608:ℚ) (1911695066,1911695069) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (7302229/8388608:ℚ) (8026582106198,8026582106213) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw148,pw149,pw150,pw151]⟩

private def gap17Cap : ℚ := 4*(pw146.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw146 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101111 : Fin 3 → ℚ := ![(-13901/131072:ℚ), (291791/524288:ℚ), (-981001/1048576:ℚ)]

private def mixed_011010101111 : ℚ := (-37869/8192:ℚ)

private def form_011010101111 : CornerBilinear := cornerBilinearOf 2 shift_011010101111 mixed_011010101111

private theorem check_011010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101111) (cross:=mixed_011010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101111) (ps:=profiles) box_011010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt25 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw90,pw120,pw81] (by decide +kernel) (gx:=gap17Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

private def pw152 := cornerPower qLo qHi (16086833/16777216:ℚ) (9355682531065,9355682531072) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (4884687/16777216:ℚ) (1414637914159,1414637914181) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (358193/16777216:ℚ) (22498688659,22498688663) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (12941105/16777216:ℚ) (6626707478463,6626707478484) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw103,pw15,![pw152,pw153,pw154,pw155]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw104.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010110 : Fin 3 → ℚ := ![(-441837/524288:ℚ), (1621415/2097152:ℚ), (-1999355/2097152:ℚ)]

private def mixed_011010110 : ℚ := (191193/131072:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt23 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw57,pw119,pw78] (by decide +kernel) (gx:=gap10Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_011010111 : RayRectangle := box_01101011.half false true

private def box_0110101110 : RayRectangle := box_011010111.half false false

private def pw156 := cornerPower qLo qHi (16490753/16777216:ℚ) (9730729882415,9730729882420) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (4480767/16777216:ℚ) (1233769296657,1233769296677) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (237825/16777216:ℚ) (11755914721,11755914725) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (12820737/16777216:ℚ) (6529282152513,6529282152535) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw118,pw15,![pw156,pw157,pw158,pw159]⟩

private def shift_0110101110 : Fin 3 → ℚ := ![(-319303/262144:ℚ), (446319/524288:ℚ), (-8194189/8388608:ℚ)]

private def mixed_0110101110 : ℚ := (177527/65536:ℚ)

private def form_0110101110 : CornerBilinear := cornerBilinearOf 2 shift_0110101110 mixed_0110101110

private theorem check_0110101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101110) (cross:=mixed_0110101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101110) (ps:=profiles) box_0110101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt31 pt27 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw19,pw120,pw78] (by decide +kernel) (gx:=gap14Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_0110101111 : RayRectangle := box_011010111.half false true

private theorem check_0110101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110101111) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw160 := cornerPower qLo qHi (32677483/33554432:ℚ) (9588946155860,9588946155866) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (17654165/33554432:ℚ) (3613679756159,3613679756186) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (3317355/33554432:ℚ) (255375568482,255375568491) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (20094571/33554432:ℚ) (4436848227138,4436848227166) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw43,pw7,![pw160,pw161,pw162,pw163]⟩

private def shift_0110110 : Fin 3 → ℚ := ![(-497235/1048576:ℚ), (2309759/4194304:ℚ), (-14884527/16777216:ℚ)]

private def mixed_0110110 : ℚ := (10571/32768:ℚ)

private def form_0110110 : CornerBilinear := cornerBilinearOf 2 shift_0110110 mixed_0110110

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110110) (cross:=mixed_0110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110110) (ps:=profiles) box_0110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt20 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw80,pw90,pw89] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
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

private def pw164 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (13556021/16777216:ℚ) (7132668270662,7132668270681) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (15804107/16777216:ℚ) (9096416280426,9096416280435) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (5167413/16777216:ℚ) (1546593297572,1546593297594) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (9361717/16777216:ℚ) (3966677994167,3966677994195) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw164,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (8061539/8388608:ℚ) (9389114197798,9389114197805) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (6618525/8388608:ℚ) (6868499823991,6868499824011) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (1770083/8388608:ℚ) (849271893635,849271893652) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (3867235/8388608:ℚ) (2930852834797,2930852834824) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw164,![pw169,pw170,pw171,pw172]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011100 : Fin 3 → ℚ := ![(-630303/2097152:ℚ), (1979213/4194304:ℚ), (-13957781/16777216:ℚ)]

private def mixed_011100 : ℚ := (26733/262144:ℚ)

private def form_011100 : CornerBilinear := cornerBilinearOf 2 shift_011100 mixed_011100

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100) (cross:=mixed_011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100) (ps:=profiles) box_011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt34 pt18 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw61,pw19,pw70] (by decide +kernel) (gx:=gap3Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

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

private def pw173 := cornerPower qLo qHi (9764249/16777216:ℚ) (4240385600714,4240385600742) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (11207271/16777216:ℚ) (5275733328790,5275733328816) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (22347161/16777216:ℚ) (15751856018147,15751856018198) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw173,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (6615065/8388608:ℚ) (6862809600112,6862809600133) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (2420761/8388608:ℚ) (1394875773774,1394875773796) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (3870695/8388608:ℚ) (2935010046649,2935010046676) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (8712217/8388608:ℚ) (10618296688773,10618296688781) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(224561/2097152:ℚ), (1330767/8388608:ℚ), (-1608703/2097152:ℚ)]

private def mixed_10000 : ℚ := (126079/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw17,pw31,pw180] (by decide +kernel) (gx:=gap7Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw181 := cornerPower qLo qHi (23538023/33554432:ℚ) (5700955076990,5700955077014) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (26793625/33554432:ℚ) (7000353537590,7000353537610) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (40315239/33554432:ℚ) (13376798212454,13376798212483) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw181,pw181,pw182,pw183]⟩

private def pw184 := cornerPower qLo qHi (30820659/33554432:ℚ) (8739815200555,8739815200565) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (14043443/33554432:ℚ) (2514468829953,2514468829979) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (19510989/33554432:ℚ) (4234361351530,4234361351558) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw184,pw185,pw186,pw184]⟩

private def shift_10001 : Fin 3 → ℚ := ![(-516969/4194304:ℚ), (225965/1048576:ℚ), (-11903533/16777216:ℚ)]

private def mixed_10001 : ℚ := (-175437/1048576:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw18,pw56,pw58] (by decide +kernel) (gx:=gap8Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw187 := cornerPower qLo qHi (1913639/2097152:ℚ) (8649006167387,8649006167398) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (340775/2097152:ℚ) (561316144849,561316144863) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (707801/2097152:ℚ) (1787901097098,1787901097122) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw187,pw188,pw189,pw187]⟩

private def pw190 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(321157/4194304:ℚ), (37283/4194304:ℚ), (-14125825/16777216:ℚ)]

private def mixed_100100 : ℚ := (-943/1048576:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt37 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw19,pw32,pw190] (by decide +kernel) (gx:=gap7Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw191 := cornerPower qLo qHi (29409403/33554432:ℚ) (8114078589126,8114078589141) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (49275/33554432:ℚ) (323300125,323300128) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (4145029/33554432:ℚ) (363497713421,363497713432) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (33603707/33554432:ℚ) (10023285318862,10023285318865) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (28471523/33554432:ℚ) (7707793217437,7707793217453) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (3305699/33554432:ℚ) (253954846280,253954846290) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (9277213/33554432:ℚ) (1303359256243,1303359256264) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (32665827/33554432:ℚ) (9583525579093,9583525579098) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (30936775/33554432:ℚ) (8792060765651,8792060765662) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1576647/33554432:ℚ) (78549848988,78549848993) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (6811961/33554432:ℚ) (798819672200,798819672216) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw199,pw200,pw201,pw199]⟩

private def pw202 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw203 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(767911/2097152:ℚ), (-566231/2097152:ℚ), (-7647785/8388608:ℚ)]

private def mixed_10010100 : ℚ := (198131/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw104,pw202,pw203] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw204 := cornerPower qLo qHi (30994743/33554432:ℚ) (8818186038442,8818186038452) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (462537/33554432:ℚ) (11246395770,11246395774) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (2559689/33554432:ℚ) (169318746620,169318746628) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (33091895/33554432:ℚ) (9782400596844,9782400596848) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw103,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (29971529/33554432:ℚ) (8361262646901,8361262646915) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (611401/33554432:ℚ) (17501633629,17501633633) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (5680055/33554432:ℚ) (598913532554,598913532569) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (32068681/33554432:ℚ) (9307342569498,9307342569505) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw103,pw43,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (31473239/33554432:ℚ) (9034926970792,9034926970801) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (15959/33554432:ℚ) (54147075,54147078) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (4178345/33554432:ℚ) (368139280003,368139280015) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw103,pw103,![pw212,pw213,pw214,pw212]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(326855/524288:ℚ), (-134191/262144:ℚ), (-15802867/16777216:ℚ)]

private def mixed_1001010100 : ℚ := (41815/32768:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw120,pw47,pw106] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw215 := cornerPower qLo qHi (15663623/16777216:ℚ) (8968591740965,8968591740974) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (65017/16777216:ℚ) (1505071319,1505071322) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1637881/16777216:ℚ) (250319321170,250319321179) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (16187911/16777216:ℚ) (9449024563194,9449024563201) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw118,pw103,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (16284421/16777216:ℚ) (9538466972287,9538466972293) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (492795/16777216:ℚ) (37303749819,37303749823) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (1017083/16777216:ℚ) (117631734782,117631734788) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (15760133/16777216:ℚ) (9056333151572,9056333151581) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw118,pw3,![pw219,pw220,pw221,pw222]⟩

private def gap20Cap : ℚ := 4*(pw137.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw137 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010 : Fin 3 → ℚ := ![(-891/65536:ℚ), (5893/1048576:ℚ), (-7630105/8388608:ℚ)]

private def mixed_10010101010 : ℚ := (-198913/32768:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt11 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw104,pw121] (by decide +kernel) (gx:=gap20Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pw223 := cornerPower qLo qHi (8291411/8388608:ℚ) (9816977161262,9816977161266) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (97197/8388608:ℚ) (8539921763,8539921766) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (621485/8388608:ℚ) (161652145820,161652145827) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (7767123/8388608:ℚ) (8851464893729,8851464893740) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw103,pw3,![pw223,pw224,pw225,pw226]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw120.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011 : Fin 3 → ℚ := ![(-36257/262144:ℚ), (257789/1048576:ℚ), (-1899353/2097152:ℚ)]

private def mixed_10010101011 : ℚ := (-450809/32768:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 2 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt46 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw104,pw61] (by decide +kernel) (gx:=gap21Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw227 := cornerPower qLo qHi (32156447/33554432:ℚ) (9347747770008,9347747770015) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (699167/33554432:ℚ) (21647623477,21647623481) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (5592289/33554432:ℚ) (584312435560,584312435574) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (30059295/33554432:ℚ) (8400102709145,8400102709158) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw43,pw103,![pw227,pw228,pw229,pw230]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(323703/524288:ℚ), (-183793/262144:ℚ), (-15796563/16777216:ℚ)]

private def mixed_1001010110 : ℚ := (141019/32768:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt43 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw119,pw62,pw61] (by decide +kernel) (gx:=gap15Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def pw231 := cornerPower qLo qHi (8092079/8388608:ℚ) (9445552686641,9445552686647) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (34385/8388608:ℚ) (1645075903,1645075906) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (820817/8388608:ℚ) (251229025896,251229025906) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (7829935/8388608:ℚ) (8965186097716,8965186097726) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw103,pw118,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (32833249/33554432:ℚ) (9661493014395,9661493014401) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (327393/33554432:ℚ) (6503494887,6503494891) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (4915487/33554432:ℚ) (476267216042,476267216055) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (29687521/33554432:ℚ) (8236033445065,8236033445079) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw43,pw118,![pw235,pw236,pw237,pw238]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(400959/524288:ℚ), (-73633/65536:ℚ), (-16239519/16777216:ℚ)]

private def mixed_10010101110 : ℚ := (218275/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt51 pt50 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw47,pw61] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def pw239 := cornerPower qLo qHi (32830399/33554432:ℚ) (9660163836197,9660163836202) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (199745/33554432:ℚ) (2971831598,2971831601) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2821185/33554432:ℚ) (197542605533,197542605542) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (31257535/33554432:ℚ) (8936980648545,8936980648555) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw103,pw137,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (33201387/33554432:ℚ) (9833751143962,9833751143966) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (171243/33554432:ℚ) (2328352371,2328352374) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (4547349/33554432:ℚ) (420984256935,420984256947) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (29531371/33554432:ℚ) (8167478934995,8167478935009) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw43,pw137,![pw243,pw244,pw245,pw246]⟩

private def shift_100101011110 : Fin 3 → ℚ := ![(771533/1048576:ℚ), (-73471/65536:ℚ), (-16238223/16777216:ℚ)]

private def mixed_100101011110 : ℚ := (93945/16384:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 2 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt52 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw90,pw81] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def pw247 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (16515015/16777216:ℚ) (9753430481796,9753430481801) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (57/16777216:ℚ) (21481,21484) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (1835065/16777216:ℚ) (299738518077,299738518087) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (15204295/16777216:ℚ) (8555337242635,8555337242647) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw247,pw137,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (33474575/33554432:ℚ) (9962305361658,9962305361661) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (79857/33554432:ℚ) (694945726,694945729) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (3225585/33554432:ℚ) (244269375359,244269375369) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (30328847/33554432:ℚ) (8519805291156,8519805291168) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw247,pw3,![pw252,pw253,pw254,pw255]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw119.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111110 : Fin 3 → ℚ := ![(215357/524288:ℚ), (145499/262144:ℚ), (-7885283/8388608:ℚ)]

private def mixed_1001010111110 : ℚ := (-27325/2048:ℚ)

private def form_1001010111110 : CornerBilinear := cornerBilinearOf 2 shift_1001010111110 mixed_1001010111110

private theorem check_1001010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111110) (cross:=mixed_1001010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111110) (ps:=profiles) box_1001010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt49 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw104,pw81] (by decide +kernel) (gx:=gap22Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private def box_10010101111110 : RayRectangle := box_1001010111111.half true false

private def pw256 := cornerPower qLo qHi (16632523/16777216:ℚ) (9863652109087,9863652109091) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (13621/16777216:ℚ) (126373527,126373530) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (1717557/16777216:ℚ) (269892159758,269892159767) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (15190731/16777216:ℚ) (8543243401181,8543243401194) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw247,pw146,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (8349231/8388608:ℚ) (9925702421475,9925702421478) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (26159/8388608:ℚ) (1066534692,1066534695) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1087953/8388608:ℚ) (392655635935,392655635947) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (7366191/8388608:ℚ) (8138300862555,8138300862570) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw43,pw146,![pw260,pw261,pw262,pw263]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw105.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw264 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw265 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw265.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111110 : Fin 3 → ℚ := ![(431889/524288:ℚ), (-222381/131072:ℚ), (-16445649/16777216:ℚ)]

private def mixed_10010101111110 : ℚ := (39479/4096:ℚ)

private def form_10010101111110 : CornerBilinear := cornerBilinearOf 2 shift_10010101111110 mixed_10010101111110

private theorem check_10010101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111110) (cross:=mixed_10010101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111110) (ps:=profiles) box_10010101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt54 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw90,pw78] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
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

private def pw266 := cornerPower qLo qHi (16328049/16777216:ℚ) (9579002012286,9579002012292) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (1647985/16777216:ℚ) (252771242786,252771242795) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (4643471/16777216:ℚ) (1305526296487,1305526296508) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (14230897/16777216:ℚ) (7703619114628,7703619114644) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw266,pw267,pw268,pw269]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(805207/2097152:ℚ), (-397739/1048576:ℚ), (-7666433/8388608:ℚ)]

private def mixed_10010110 : ℚ := (213689/131072:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 2 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt40 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw47,pw57,pw121] (by decide +kernel) (gx:=gap18Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def pw270 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (3972291/4194304:ℚ) (9174132560585,9174132560594) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (302275/4194304:ℚ) (154726399412,154726399419) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (1008445/4194304:ℚ) (1044470137426,1044470137445) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (3710147/4194304:ℚ) (8233243679974,8233243679988) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw270,pw43,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (4114439/4194304:ℚ) (9699887773370,9699887773375) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (182279/4194304:ℚ) (69406907202,69406907207) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (866297/4194304:ℚ) (820940407278,820940407295) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (3590151/4194304:ℚ) (7815202539612,7815202539628) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw270,pw103,![pw275,pw276,pw277,pw278]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw104.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011100 : Fin 3 → ℚ := ![(371999/1048576:ℚ), (-42009/131072:ℚ), (-15245749/16777216:ℚ)]

private def mixed_1001011100 : ℚ := (10311/8192:ℚ)

private def form_1001011100 : CornerBilinear := cornerBilinearOf 2 shift_1001011100 mixed_1001011100

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011100) (cross:=mixed_1001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011100) (ps:=profiles) box_1001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt50 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw105,pw44,pw81] (by decide +kernel) (gx:=gap25Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001011101 : RayRectangle := box_100101110.half false true

private def box_10010111010 : RayRectangle := box_1001011101.half true false

private def pw279 := cornerPower qLo qHi (32336793/33554432:ℚ) (9430976965093,9430976965100) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (1928089/33554432:ℚ) (108058606134,108058606141) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (7509095/33554432:ℚ) (932217274679,932217274697) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (29191065/33554432:ℚ) (8018808561308,8018808561323) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw270,pw247,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower qLo qHi (16596071/16777216:ℚ) (9829411505785,9829411505789) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (1391719/16777216:ℚ) (193369834167,193369834175) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (4375449/16777216:ℚ) (1188123854584,1188123854604) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (13974631/16777216:ℚ) (7484906766426,7484906766444) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw15,pw247,![pw283,pw284,pw285,pw286]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw47.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw105.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111010 : Fin 3 → ℚ := ![(130245/524288:ℚ), (-1585/8192:ℚ), (-7435357/8388608:ℚ)]

private def mixed_10010111010 : ℚ := (22421/32768:ℚ)

private def form_10010111010 : CornerBilinear := cornerBilinearOf 2 shift_10010111010 mixed_10010111010

private theorem check_10010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111010) (cross:=mixed_10010111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111010) (ps:=profiles) box_10010111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt59 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw104,pw202,pw78] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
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

private def pw287 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (16262279/16777216:ℚ) (9517918983693,9517918983699) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (533639/16777216:ℚ) (42321641525,42321641530) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (3136377/16777216:ℚ) (700946817172,700946817187) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (14689415/16777216:ℚ) (8100713312215,8100713312229) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw287,pw103,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (16579159/16777216:ℚ) (9813540417194,9813540417198) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (326231/16777216:ℚ) (19400843789,19400843793) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (2819497/16777216:ℚ) (592065907736,592065907750) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (14482007/16777216:ℚ) (7920177859255,7920177859271) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw287,pw118,![pw292,pw293,pw294,pw295]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw104.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101111000 : Fin 3 → ℚ := ![(242261/524288:ℚ), (-162341/262144:ℚ), (-15604727/16777216:ℚ)]

private def mixed_100101111000 : ℚ := (21521/8192:ℚ)

private def form_100101111000 : CornerBilinear := cornerBilinearOf 2 shift_100101111000 mixed_100101111000

private theorem check_100101111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111000) (cross:=mixed_100101111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111000) (ps:=profiles) box_100101111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw47,pw78] (by decide +kernel) (gx:=gap28Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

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

private def pw296 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (1802559/2097152:ℚ) (7866904878790,7866904878805) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (753983/2097152:ℚ) (1976292930528,1976292930552) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (1081025/2097152:ℚ) (3498299842950,3498299842978) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (2064703/2097152:ℚ) (9755872739886,9755872739891) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw296,pw7,![pw297,pw298,pw299,pw300]⟩

private def pw301 := cornerPower qLo qHi (32516435/33554432:ℚ) (9514151648011,9514151648017) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (7350611/33554432:ℚ) (901226186830,901226186848) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (13620909/33554432:ℚ) (2395619057991,2395619058017) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (28322131/33554432:ℚ) (7643790532482,7643790532499) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw296,pw15,![pw301,pw302,pw303,pw304]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw305 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw306 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1001100 : Fin 3 → ℚ := ![(340707/1048576:ℚ), (-464303/2097152:ℚ), (-1895937/2097152:ℚ)]

private def mixed_1001100 : ℚ := (482473/524288:ℚ)

private def form_1001100 : CornerBilinear := cornerBilinearOf 2 shift_1001100 mixed_1001100

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100) (cross:=mixed_1001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100) (ps:=profiles) box_1001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt40 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw305,pw306,pw203] (by decide +kernel) (gx:=gap29Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw307 := cornerPower qLo qHi (15322451/16777216:ℚ) (8660953449521,8660953449533) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (4836691/16777216:ℚ) (1392670396638,1392670396659) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (7746221/16777216:ℚ) (2937913574047,2937913574074) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw296,pw296,![pw307,pw308,pw309,pw307]⟩

private def pw310 := cornerPower qLo qHi (16301405/16777216:ℚ) (9554239368267,9554239368273) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (5815645/16777216:ℚ) (1865193409413,1865193409437) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (8864419/16777216:ℚ) (3637935896941,3637935896969) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (14204253/16777216:ℚ) (7680771387893,7680771387910) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw7,pw296,![pw310,pw311,pw312,pw313]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw305.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw305 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw305.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw305 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010 : Fin 3 → ℚ := ![(204665/2097152:ℚ), (227773/2097152:ℚ), (-13602099/16777216:ℚ)]

private def mixed_10011010 : ℚ := (21807/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt39 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw46,pw17,pw121] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def box_1001101100 : RayRectangle := box_100110110.half true false

private def pw314 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (7892791/8388608:ℚ) (9079522430488,9079522430496) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (2125623/8388608:ℚ) (1135114200206,1135114200225) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (3641545/8388608:ℚ) (2664421334442,2664421334468) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (7368503/8388608:ℚ) (8142349766292,8142349766306) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw296,pw314,![pw315,pw316,pw317,pw318]⟩

private def pw319 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (31622411/33554432:ℚ) (9102892819491,9102892819499) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (10650891/33554432:ℚ) (1622227746580,1622227746603) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (16612085/33554432:ℚ) (3281482862765,3281482862793) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (29525259/33554432:ℚ) (8164799887214,8164799887228) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw319,pw296,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower qLo qHi (8135191/8388608:ℚ) (9525436748059,9525436748065) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (2368023/8388608:ℚ) (1347019193114,1347019193135) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (3923433/8388608:ℚ) (2998643764234,2998643764261) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (7086615/8388608:ℚ) (7654200159945,7654200159962) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw319,pw314,![pw324,pw325,pw326,pw327]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw305.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw305 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw19.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101100 : Fin 3 → ℚ := ![(118521/1048576:ℚ), (18715/262144:ℚ), (-216327/262144:ℚ)]

private def mixed_1001101100 : ℚ := (7909/65536:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt70 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw57,pw16,pw81] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half true true

private def pw328 := cornerPower qLo qHi (33476205/33554432:ℚ) (9963074239877,9963074239881) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (8310381/33554432:ℚ) (1094733311120,1094733311139) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (14758291/33554432:ℚ) (2720332363571,2720332363598) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (27184749/33554432:ℚ) (7163008956617,7163008956636) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw319,pw15,![pw328,pw329,pw330,pw331]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101101 : Fin 3 → ℚ := ![(64063/524288:ℚ), (44325/1048576:ℚ), (-13997603/16777216:ℚ)]

private def mixed_1001101101 : ℚ := (4915/32768:ℚ)

private def form_1001101101 : CornerBilinear := cornerBilinearOf 2 shift_1001101101 mixed_1001101101

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101101) (cross:=mixed_1001101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101101) (ps:=profiles) box_1001101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt67 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw19,pw32,pw78] (by decide +kernel) (gx:=gap32Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 true check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half false true

private def box_1001101110 : RayRectangle := box_100110111.half true false

private def pw332 := cornerPower qLo qHi (4189285/4194304:ℚ) (9981040615588,9981040615591) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (1305701/4194304:ℚ) (1572951671129,1572951671152) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (2102171/4194304:ℚ) (3345986196570,3345986196598) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (3402853/4194304:ℚ) (7178916638884,7178916638903) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw7,pw314,![pw332,pw333,pw334,pw335]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw46.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101110 : Fin 3 → ℚ := ![(109475/1048576:ℚ), (41021/524288:ℚ), (-6890803/8388608:ℚ)]

private def mixed_1001101110 : ℚ := (6883/65536:ℚ)

private def form_1001101110 : CornerBilinear := cornerBilinearOf 2 shift_1001101110 mixed_1001101110

private theorem check_1001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101110) (cross:=mixed_1001101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101110) (ps:=profiles) box_1001101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt72 pt69 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw305,pw306,pw78] (by decide +kernel) (gx:=gap35Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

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

private def box_100111000 : RayRectangle := box_10011100.half true false

private def box_1001110000 : RayRectangle := box_100111000.half false false

private def pw336 := cornerPower qLo qHi (31618649/33554432:ℚ) (9101176464484,9101176464493) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (4355673/33554432:ℚ) (393207933555,393207933566) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (10324391/33554432:ℚ) (1544118976188,1544118976210) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (29521497/33554432:ℚ) (8163151066532,8163151066546) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw15,pw270,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (15781603/16777216:ℚ) (9075895298849,9075895298858) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (3198691/16777216:ℚ) (723147737967,723147737983) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (6238493/16777216:ℚ) (2084665543211,2084665543236) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (14733027/16777216:ℚ) (8138865597988,8138865598002) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw314,pw15,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (32545289/33554432:ℚ) (9527536231193,9527536231199) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (5282313/33554432:ℚ) (533817465928,533817465942) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (11494903/33554432:ℚ) (1830647748442,1830647748466) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (28350985/33554432:ℚ) (7656136844262,7656136844278) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw314,pw270,![pw344,pw345,pw346,pw347]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw44.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw47.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110000 : Fin 3 → ℚ := ![(88481/524288:ℚ), (-25217/1048576:ℚ), (-3589063/4194304:ℚ)]

private def mixed_1001110000 : ℚ := (9171/32768:ℚ)

private def form_1001110000 : CornerBilinear := cornerBilinearOf 2 shift_1001110000 mixed_1001110000

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110000) (cross:=mixed_1001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110000) (ps:=profiles) box_1001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw62,pw305,pw81] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_1001110001 : RayRectangle := box_100111000.half false true

private def pw348 := cornerPower qLo qHi (33483647/33554432:ℚ) (9966584942481,9966584942484) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (6220671/33554432:ℚ) (691744766591,691744766606) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (12653697/33554432:ℚ) (2131655071855,2131655071880) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (27192191/33554432:ℚ) (7166117189815,7166117189834) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw296,pw270,![pw348,pw349,pw350,pw351]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw19.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw352 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_1001110001 : Fin 3 → ℚ := ![(154831/1048576:ℚ), (-3931/524288:ℚ), (-14245597/16777216:ℚ)]

private def mixed_1001110001 : ℚ := (14871/65536:ℚ)

private def form_1001110001 : CornerBilinear := cornerBilinearOf 2 shift_1001110001 mixed_1001110001

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110001) (cross:=mixed_1001110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110001) (ps:=profiles) box_1001110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt77 pt67 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw44,pw352,pw78] (by decide +kernel) (gx:=gap38Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private def box_1001110010 : RayRectangle := box_100111001.half false false

private def box_10011100100 : RayRectangle := box_1001110010.half true false

private def pw353 := cornerPower qLo qHi (32132143/33554432:ℚ) (9336552369081,9336552369088) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (3820591/33554432:ℚ) (319446935261,319446935271) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (9810897/33554432:ℚ) (1424179608701,1424179608723) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (28986415/33554432:ℚ) (7929888788778,7929888788794) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw15,pw287,![pw353,pw354,pw355,pw356]⟩

private def pw357 := cornerPower qLo qHi (8261839/8388608:ℚ) (9761540696408,9761540696413) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (1183951/8388608:ℚ) (448970034303,448970034316) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (2748209/8388608:ℚ) (1705546432893,1705546432916) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (6951119/8388608:ℚ) (7423544326434,7423544326452) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw314,pw287,![pw357,pw358,pw359,pw360]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw90.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100100 : Fin 3 → ℚ := ![(95249/524288:ℚ), (-17457/262144:ℚ), (-14490085/16777216:ℚ)]

private def mixed_10011100100 : ℚ := (11427/32768:ℚ)

private def form_10011100100 : CornerBilinear := cornerBilinearOf 2 shift_10011100100 mixed_10011100100

private theorem check_10011100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100100) (cross:=mixed_10011100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100100) (ps:=profiles) box_10011100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt79 pt77 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw47,pw57,pw78] (by decide +kernel) (gx:=gap36Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_10011100101 : RayRectangle := box_1001110010.half true true

private def box_100111001010 : RayRectangle := box_10011100101.half false false

private theorem check_100111001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001010 :=
  adaptiveCornerCheck_omitted (r:=box_100111001010) (main:=2) ![⟨(1223172958066,1223172958086),
    (4444444444440,4444444444509),
    (4761456152524,4761456152591)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (9053944576526,9053944576545),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100111001011 : RayRectangle := box_10011100101.half false true

private theorem check_100111001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111001011) (main:=2) ![(137767/1048576:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (27741/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100101 :=
  adaptiveCornerCheck_split box_10011100101 false check_100111001010 check_100111001011

private theorem check_1001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110010 :=
  adaptiveCornerCheck_split box_1001110010 true check_10011100100 check_10011100101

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
  adaptiveCornerCheck_omitted_mixed (r:=box_10011101) (main:=2) ![(109149/524288:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw361 := cornerPower qLo qHi (13587889/16777216:ℚ) (7159262781341,7159262781360) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (9393585/16777216:ℚ) (3988100842646,3988100842673) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (11577935/16777216:ℚ) (5554951996848,5554951996873) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (17782193/16777216:ℚ) (10965911813805,10965911813815) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw7,pw164,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (14063999/16777216:ℚ) (7560914523304,7560914523321) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (15296129/16777216:ℚ) (8637383588399,8637383588411) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (18258303/16777216:ℚ) (11434899106486,11434899106499) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw164,pw0,![pw365,pw365,pw366,pw367]⟩

private def pw368 := cornerPower qLo qHi (15700169/16777216:ℚ) (9001780196701,9001780196710) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (11505865/16777216:ℚ) (5500246543245,5500246543270) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (13659959/16777216:ℚ) (7219541295747,7219541295766) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw164,pw164,![pw368,pw369,pw370,pw368]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw70.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101000 : Fin 3 → ℚ := ![(1065989/4194304:ℚ), (-174281/4194304:ℚ), (-15055197/16777216:ℚ)]

private def mixed_101000 : ℚ := (365415/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw89,pw81,pw63] (by decide +kernel) (gx:=gap19Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw371 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (29395637/33554432:ℚ) (8108059645262,8108059645277) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (21007029/33554432:ℚ) (4760384090187,4760384090214) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (25130315/33554432:ℚ) (6324189178523,6324189178546) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (33589941/33554432:ℚ) (10016778066968,10016778066971) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw371,pw164,![pw372,pw373,pw374,pw375]⟩

private def pw376 := cornerPower qLo qHi (32805651/33554432:ℚ) (9648624743614,9648624743620) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (16028435/33554432:ℚ) (3100636674238,3100636674265) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (21720301/33554432:ℚ) (5019100135164,5019100135190) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (28611347/33554432:ℚ) (7767875027894,7767875027910) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw371,pw7,![pw376,pw377,pw378,pw379]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw380 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_1010010 : Fin 3 → ℚ := ![(290947/1048576:ℚ), (-390045/4194304:ℚ), (-15272173/16777216:ℚ)]

private def mixed_1010010 : ℚ := (234867/524288:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt39 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw380,pw70,pw203] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def pw381 := cornerPower qLo qHi (31082301/33554432:ℚ) (8857701274863,8857701274874) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (18499389/33554432:ℚ) (3891710925621,3891710925649) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (23443651/33554432:ℚ) (5664769964612,5664769964636) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw371,pw371,![pw381,pw382,pw383,pw381]⟩

private def pw384 := cornerPower qLo qHi (4135105/4194304:ℚ) (9777221439493,9777221439497) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (2562241/4194304:ℚ) (4578832323792,4578832323819) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (3204927/4194304:ℚ) (6528451581794,6528451581816) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (3610817/4194304:ℚ) (7886624690866,7886624690881) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw164,pw371,![pw384,pw385,pw386,pw387]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw80.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw80.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110 : Fin 3 → ℚ := ![(129423/2097152:ℚ), (189839/1048576:ℚ), (-806235/1048576:ℚ)]

private def mixed_10100110 : ℚ := (3081/131072:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt86 pt83 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw31,pw89,pw106] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def pw388 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (31939121/33554432:ℚ) (9247814642575,9247814642583) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (17259057/33554432:ℚ) (3486336429980,3486336430007) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (22586831/33554432:ℚ) (5340150809916,5340150809942) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (29841969/33554432:ℚ) (8304048539109,8304048539122) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw371,pw388,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (8020339/8388608:ℚ) (9313173820834,9313173820841) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (4874611/8388608:ℚ) (4230046989322,4230046989349) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (6135437/8388608:ℚ) (6091043783243,6091043783266) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (7496051/8388608:ℚ) (8366867750423,8366867750436) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw393,pw371,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower qLo qHi (32935923/33554432:ℚ) (9709422936386,9709422936391) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (18255859/33554432:ℚ) (3810824398026,3810824398053) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (23687181/33554432:ℚ) (5758320032694,5758320032719) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (28741619/33554432:ℚ) (7824007168628,7824007168644) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw393,pw388,![pw398,pw399,pw400,pw401]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw80.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw33.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011100 : Fin 3 → ℚ := ![(72051/1048576:ℚ), (84613/524288:ℚ), (-13108035/16777216:ℚ)]

private def mixed_1010011100 : ℚ := (2253/65536:ℚ)

private def form_1010011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011100 mixed_1010011100

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100) (cross:=mixed_1010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100) (ps:=profiles) box_1010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt88 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw17,pw70,pw81] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1010011101 : RayRectangle := box_101001110.half true true

private def box_10100111010 : RayRectangle := box_1010011101.half false false

private def pw402 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (506835/524288:ℚ) (9477543569178,9477543569184) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (277459/524288:ℚ) (3647221747076,3647221747104) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (361517/524288:ℚ) (5547812345871,5547812345896) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (457683/524288:ℚ) (8062673473156,8062673473170) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw402,pw388,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower qLo qHi (33302557/33554432:ℚ) (9881286905158,9881286905162) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (16525341/33554432:ℚ) (3254365955040,3254365955067) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (22271971/33554432:ℚ) (5222645649782,5222645649808) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (28059677/33554432:ℚ) (7531827453842,7531827453859) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw402,pw7,![pw407,pw408,pw409,pw410]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (21/32:ℚ) pw80.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((21/32:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap48Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100111010 : Fin 3 → ℚ := ![(19343/262144:ℚ), (76893/524288:ℚ), (-13248635/16777216:ℚ)]

private def mixed_10100111010 : ℚ := (1413/32768:ℚ)

private def form_10100111010 : CornerBilinear := cornerBilinearOf 2 shift_10100111010 mixed_10100111010

private theorem check_10100111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100111010) (cross:=mixed_10100111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100111010) (ps:=profiles) box_10100111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt85 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw306,pw18,pw78] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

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

private def pw411 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (32581047/33554432:ℚ) (9544133025310,9544133025316) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (19998135/33554432:ℚ) (4403147165453,4403147165480) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (25090633/33554432:ℚ) (6308368729746,6308368729769) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (29435319/33554432:ℚ) (8125414381178,8125414381193) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw411,pw371,![pw412,pw413,pw414,pw415]⟩

private def pw416 := cornerPower qLo qHi (33434561/33554432:ℚ) (9943437449410,9943437449414) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (18754497/33554432:ℚ) (3977113523141,3977113523169) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (24237119/33554432:ℚ) (5971646575514,5971646575537) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (28191681/33554432:ℚ) (7588064246861,7588064246878) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw411,pw388,![pw416,pw417,pw418,pw419]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (23/32:ℚ) pw31.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((23/32:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100111100 : Fin 3 → ℚ := ![(35127/524288:ℚ), (170843/1048576:ℚ), (-3272067/4194304:ℚ)]

private def mixed_10100111100 : ℚ := (1053/32768:ℚ)

private def form_10100111100 : CornerBilinear := cornerBilinearOf 2 shift_10100111100 mixed_10100111100

private theorem check_10100111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100111100) (cross:=mixed_10100111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100111100) (ps:=profiles) box_10100111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt90 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw80,pw70,pw78] (by decide +kernel) (gx:=gap49Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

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

private def pw420 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (30137141/33554432:ℚ) (8434608327495,8434608327507) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (32777419/33554432:ℚ) (9635467404996,9635467405001) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (34331445/33554432:ℚ) (10369504412785,10369504412791) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw420,pw0,![pw421,pw421,pw422,pw423]⟩

private def pw424 := cornerPower qLo qHi (33405661/33554432:ℚ) (9929818364342,9929818364345) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (25017053/33554432:ℚ) (6279072521615,6279072521638) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (29508899/33554432:ℚ) (8157630472132,8157630472146) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (29211357/33554432:ℚ) (8027645300398,8027645300413) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw420,pw164,![pw424,pw425,pw426,pw427]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw70.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100 : Fin 3 → ℚ := ![(103289/2097152:ℚ), (224761/1048576:ℚ), (-3119241/4194304:ℚ)]

private def mixed_1010100 : ℚ := (955/131072:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt83 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw78,pw121,pw71] (by decide +kernel) (gx:=gap50Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half false false

private def pw428 := cornerPower qLo qHi (3969797/4194304:ℚ) (9165004896898,9165004896906) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (3445509/4194304:ℚ) (7322069973743,7322069973762) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (3894523/4194304:ℚ) (8891095633891,8891095633901) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw420,pw420,![pw428,pw429,pw430,pw428]⟩

private def pw431 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (1946357/2097152:ℚ) (8884550786006,8884550786016) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (2116875/2097152:ℚ) (10149469809279,10149469809283) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (2077429/2097152:ℚ) (9851350230702,9851350230706) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw431,pw0,![pw432,pw432,pw433,pw434]⟩

private def pw435 := cornerPower qLo qHi (32762537/33554432:ℚ) (9628534413850,9628534413856) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (28568233/33554432:ℚ) (7749330757841,7749330757857) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (32249175/33554432:ℚ) (9390507485062,9390507485069) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (30665385/33554432:ℚ) (8670130537810,8670130537821) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw431,pw420,![pw435,pw436,pw437,pw438]⟩

private def pw439 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw439.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw439 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw439.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw439 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100 : Fin 3 → ℚ := ![(47285/1048576:ℚ), (470177/2097152:ℚ), (-12311731/16777216:ℚ)]

private def mixed_101010100 : ℚ := (205/65536:ℚ)

private def form_101010100 : CornerBilinear := cornerBilinearOf 2 shift_101010100 mixed_101010100

private theorem check_101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100) (cross:=mixed_101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100) (ps:=profiles) box_101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt97 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw81,pw106,pw106] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def pw440 := cornerPower qLo qHi (7987269/8388608:ℚ) (9252383588315,9252383588323) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (7462981/8388608:ℚ) (8308439555211,8308439555224) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (8265659/8388608:ℚ) (9768695252940,9768695252944) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw431,pw431,![pw440,pw441,pw442,pw440]⟩

private def pw443 := cornerPower qLo qHi (32146283/33554432:ℚ) (9343065220011,9343065220018) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (34962581/33554432:ℚ) (10673264619114,10673264619122) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw443,pw443,pw444,pw443]⟩

private def pw445 := cornerPower qLo qHi (32953553/33554432:ℚ) (9717661715645,9717661715650) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (30856401/33554432:ℚ) (8755884813940,8755884813951) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (34155311/33554432:ℚ) (10285311511594,10285311511599) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw0,pw431,![pw445,pw446,pw447,pw446]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw81.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw81.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101010 : Fin 3 → ℚ := ![(45509/1048576:ℚ), (119901/524288:ℚ), (-12236315/16777216:ℚ)]

private def mixed_1010101010 : ℚ := (47/32768:ℚ)

private def form_1010101010 : CornerBilinear := cornerBilinearOf 2 shift_1010101010 mixed_1010101010

private theorem check_1010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101010) (cross:=mixed_1010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101010) (ps:=profiles) box_1010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt100 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw61,pw203,pw121] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_1010101011 : RayRectangle := box_101010101.half true true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def pw448 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (16225657/16777216:ℚ) (9483969325061,9483969325067) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (15177081/16777216:ℚ) (8531079256399,8531079256411) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (16804487/16777216:ℚ) (10025775466645,10025775466649) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (15701369/16777216:ℚ) (9002870717676,9002870717685) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw448,pw431,![pw449,pw450,pw451,pw452]⟩

private def pw453 := cornerPower qLo qHi (33264627/33554432:ℚ) (9863455193075,9863455193079) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (29070323/33554432:ℚ) (7966302282311,7966302282326) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (32795661/33554432:ℚ) (9643968212053,9643968212058) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (30118899/33554432:ℚ) (8426517789290,8426517789303) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw448,pw420,![pw453,pw454,pw455,pw456]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw81.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw439.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw439 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010110 : Fin 3 → ℚ := ![(12135/262144:ℚ), (230675/1048576:ℚ), (-12373235/16777216:ℚ)]

private def mixed_10101010110 : ℚ := (37/8192:ℚ)

private def form_10101010110 : CornerBilinear := cornerBilinearOf 2 shift_10101010110 mixed_10101010110

private theorem check_10101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010110) (cross:=mixed_10101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010110) (ps:=profiles) box_10101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt99 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw78,pw106,pw61] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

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

private def pw457 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (32578653/33554432:ℚ) (9543021536099,9543021536105) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (26287197/33554432:ℚ) (6791802999881,6791802999901) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (30335907/33554432:ℚ) (8522948889336,8522948889349) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (30481501/33554432:ℚ) (8587872725285,8587872725297) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw420,pw457,![pw458,pw459,pw460,pw461]⟩

private def pw462 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (32260453/33554432:ℚ) (9395713027044,9395713027051) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (28066149/33554432:ℚ) (7534581076908,7534581076926) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (31702683/33554432:ℚ) (9139544149135,9139544149143) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (31211877/33554432:ℚ) (8916298943193,8916298943203) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw462,pw420,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower qLo qHi (33080459/33554432:ℚ) (9777042962834,9777042962839) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (26789003/33554432:ℚ) (6998439654001,6998439654021) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (30882677/33554432:ℚ) (8767705458424,8767705458434) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (29934731/33554432:ℚ) (8344997793081,8344997793094) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw462,pw457,![pw467,pw468,pw469,pw470]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw439.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw439 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap58Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw56.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101011000 : Fin 3 → ℚ := ![(26005/524288:ℚ), (220711/1048576:ℚ), (-6256557/8388608:ℚ)]

private def mixed_10101011000 : ℚ := (271/32768:ℚ)

private def form_10101011000 : CornerBilinear := cornerBilinearOf 2 shift_10101011000 mixed_10101011000

private theorem check_10101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101011000) (cross:=mixed_10101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101011000) (ps:=profiles) box_10101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw89,pw61,pw61] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_10101011001 : RayRectangle := box_1010101100.half false true

private theorem check_10101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101011001) (main:=2) ![(447885/524288:ℚ), (188043/262144:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (424375/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw471 := cornerPower qLo qHi (32236635/33554432:ℚ) (9384720696902,9384720696909) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (21750875/33554432:ℚ) (5030302507481,5030302507507) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (26483621/33554432:ℚ) (6872415330230,6872415330250) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (30139483/33554432:ℚ) (8435647239162,8435647239175) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw164,pw393,![pw471,pw472,pw473,pw474]⟩

private def pw475 := cornerPower qLo qHi (16201465/16777216:ℚ) (9461567203640,9461567203646) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (12007161/16777216:ℚ) (5884876351079,5884876351103) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (14207239/16777216:ℚ) (7683330692248,7683330692265) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (15152889/16777216:ℚ) (8509536368290,8509536368303) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw457,pw164,![pw475,pw476,pw477,pw478]⟩

private def pw479 := cornerPower qLo qHi (33238031/33554432:ℚ) (9850958930208,9850958930212) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (22752271/33554432:ℚ) (5402278641290,5402278641315) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (27579377/33554432:ℚ) (7328514831600,7328514831619) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (29043727/33554432:ℚ) (7954753771144,7954753771159) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw457,pw393,![pw479,pw480,pw481,pw482]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw70.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap60Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw31.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000 : Fin 3 → ℚ := ![(3771/65536:ℚ), (197927/1048576:ℚ), (-6399903/8388608:ℚ)]

private def mixed_1010110000 : ℚ := (299/16384:ℚ)

private def form_1010110000 : CornerBilinear := cornerBilinearOf 2 shift_1010110000 mixed_1010110000

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000) (cross:=mixed_1010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000) (ps:=profiles) box_1010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt108 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw18,pw439,pw81] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_1010110001 : RayRectangle := box_101011000.half true true

private def box_10101100010 : RayRectangle := box_1010110001.half false false

private def box_101011000100 : RayRectangle := box_10101100010.half true false

private def pw483 := cornerPower qLo qHi (16328863/16777216:ℚ) (9579758907394,9579758907400) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (10561695/16777216:ℚ) (4802244771142,4802244771169) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (13031265/16777216:ℚ) (6700030870301,6700030870322) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (14755999/16777216:ℚ) (8158988363195,8158988363209) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw164,pw402,![pw483,pw484,pw485,pw486]⟩

private def pw487 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (32737303/33554432:ℚ) (9616783006061,9616783006067) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (22251543/33554432:ℚ) (5215055327575,5215055327601) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (27031529/33554432:ℚ) (7099125628698,7099125628717) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (29591575/33554432:ℚ) (8193885235226,8193885235240) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw487,pw393,![pw488,pw489,pw490,pw491]⟩

private def pw492 := cornerPower qLo qHi (33158027/33554432:ℚ) (9813403913599,9813403913603) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (21623691/33554432:ℚ) (4983762670204,4983762670230) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (26610805/33554432:ℚ) (6924798609642,6924798609662) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (28963723/33554432:ℚ) (7920051738405,7920051738421) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw487,pw402,![pw492,pw493,pw494,pw495]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw70.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap62Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw380.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw380 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000100 : Fin 3 → ℚ := ![(15847/262144:ℚ), (94389/524288:ℚ), (-12901165/16777216:ℚ)]

private def mixed_101011000100 : ℚ := (367/16384:ℚ)

private def form_101011000100 : CornerBilinear := cornerBilinearOf 2 shift_101011000100 mixed_101011000100

private theorem check_101011000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000100) (cross:=mixed_101011000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000100) (ps:=profiles) box_101011000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt111 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw31,pw56,pw78] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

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

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half false false

private def box_1011000000 : RayRectangle := box_101100000.half true false

private def pw496 := cornerPower qLo qHi (31705347/33554432:ℚ) (9140761434505,9140761434514) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (12830979/33554432:ℚ) (2179183747122,2179183747148) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (18626301/33554432:ℚ) (3934111778499,3934111778526) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (29608195/33554432:ℚ) (8201180534919,8201180534933) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw7,pw319,![pw496,pw497,pw498,pw499]⟩

private def pw500 := cornerPower qLo qHi (15906295/16777216:ℚ) (9189814601360,9189814601368) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (7517687/16777216:ℚ) (2801725343801,2801725343828) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (10308105/16777216:ℚ) (4620780608298,4620780608325) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (14857719/16777216:ℚ) (8248312114883,8248312114896) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw388,pw7,![pw500,pw501,pw502,pw503]⟩

private def pw504 := cornerPower qLo qHi (8173293/8388608:ℚ) (9596244049248,9596244049254) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (3454701/8388608:ℚ) (2451018243972,2451018243998) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (4933907/8388608:ℚ) (4311891476978,4311891477006) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (7124717/8388608:ℚ) (7719529707596,7719529707612) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw388,pw319,![pw504,pw505,pw506,pw507]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap64Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw46.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000000 : Fin 3 → ℚ := ![(89493/1048576:ℚ), (4095/32768:ℚ), (-13448283/16777216:ℚ)]

private def mixed_1011000000 : ℚ := (2053/32768:ℚ)

private def form_1011000000 : CornerBilinear := cornerBilinearOf 2 shift_1011000000 mixed_1011000000

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000000) (cross:=mixed_1011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000000) (ps:=profiles) box_1011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt114 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw32,pw80,pw81] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_1011000001 : RayRectangle := box_101100000.half true true

private def box_10110000010 : RayRectangle := box_1011000001.half false false

private def pw508 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (8049763/8388608:ℚ) (9367385293718,9367385293725) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (3331171/8388608:ℚ) (2313570180839,2313570180865) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (4795293/8388608:ℚ) (4121474583007,4121474583034) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (7263331/8388608:ℚ) (7958920266002,7958920266018) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw508,pw319,![pw509,pw510,pw511,pw512]⟩

private def pw513 := cornerPower qLo qHi (8273487/8388608:ℚ) (9783362518333,9783362518338) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (3030607/8388608:ℚ) (1991556077666,1991556077690) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (4571569/8388608:ℚ) (3820892870164,3820892870192) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (6962767/8388608:ℚ) (7443270356342,7443270356359) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw508,pw296,![pw513,pw514,pw515,pw516]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (17/32:ℚ) pw16.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap66Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw305.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw305 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000010 : Fin 3 → ℚ := ![(6069/65536:ℚ), (110041/1048576:ℚ), (-3399649/4194304:ℚ)]

private def mixed_10110000010 : ℚ := (2567/32768:ℚ)

private def form_10110000010 : CornerBilinear := cornerBilinearOf 2 shift_10110000010 mixed_10110000010

private theorem check_10110000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000010) (cross:=mixed_10110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000010) (ps:=profiles) box_10110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt69 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw352,pw17,pw78] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_10110000011 : RayRectangle := box_1011000001.half false true

private theorem check_10110000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000011 :=
  adaptiveCornerCheck_omitted (r:=box_10110000011) (main:=2) ![⟨(3842044763828,3842044763856),
    (6907329645557,6907329645606),
    (7142184228789,7142184228836)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_split box_1011000001 false check_10110000010 check_10110000011

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private def box_1011000010 : RayRectangle := box_101100001.half true false

private def box_10110000100 : RayRectangle := box_1011000010.half false false

private def pw517 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (32308989/33554432:ℚ) (9418127745107,9418127745114) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (15531773/33554432:ℚ) (2949743863216,2949743863244) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (21168387/33554432:ℚ) (4818468610836,4818468610863) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (29163261/33554432:ℚ) (8006706338153,8006706338168) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw517,pw7,![pw518,pw519,pw520,pw521]⟩

private def pw522 := cornerPower qLo qHi (33187677/33554432:ℚ) (9827315870972,9827315870976) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (14313309/33554432:ℚ) (2591482446674,2591482446701) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (20289699/33554432:ℚ) (4505328341742,4505328341769) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (27944797/33554432:ℚ) (7483011648622,7483011648640) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw517,pw319,![pw522,pw523,pw524,pw525]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (19/32:ℚ) pw33.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((19/32:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000100 : Fin 3 → ℚ := ![(43041/524288:ℚ), (66951/524288:ℚ), (-838599/1048576:ℚ)]

private def mixed_10110000100 : ℚ := (947/16384:ℚ)

private def form_10110000100 : CornerBilinear := cornerBilinearOf 2 shift_10110000100 mixed_10110000100

private theorem check_10110000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000100) (cross:=mixed_10110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000100) (ps:=profiles) box_10110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt116 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw32,pw380,pw78] (by decide +kernel) (gx:=gap67Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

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

private def box_10110001 : RayRectangle := box_1011000.half false true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10110001) (main:=2) ![(494319/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 false check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half true true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1011001) (main:=2) ![(345901/1048576:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 true check_1011000 check_1011001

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

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def pw526 := cornerPower qLo qHi (32531579/33554432:ℚ) (9521175670415,9521175670421) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (2071429/33554432:ℚ) (121065335241,121065335248) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (1022853/33554432:ℚ) (39563729803,39563729807) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (31483003/33554432:ℚ) (9039369899783,9039369899792) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw3,pw118,![pw526,pw527,pw528,pw529]⟩

private def pw530 := cornerPower qLo qHi (32312413/33554432:ℚ) (9419709748523,9419709748530) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (1242019/33554432:ℚ) (53818720228,53818720233) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (1766307/33554432:ℚ) (94044690775,94044690781) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (31788125/33554432:ℚ) (9178615730757,9178615730766) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw137,pw3,![pw530,pw531,pw532,pw533]⟩

private def pw534 := cornerPower qLo qHi (32919347/33554432:ℚ) (9701679060698,9701679060703) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (1683661/33554432:ℚ) (87166332895,87166332901) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (1159373/33554432:ℚ) (48254183526,48254183531) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (31346483/33554432:ℚ) (8977322185567,8977322185577) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw137,pw118,![pw534,pw535,pw536,pw537]⟩

private def gap68Cap : ℚ := 4*(pw146.cert.values.hi)

private theorem gap68 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_uniform pw146 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000 : Fin 3 → ℚ := ![(-12843/262144:ℚ), (30135/524288:ℚ), (-7630105/8388608:ℚ)]

private def mixed_1100000000000 : ℚ := (-112781/8192:ℚ)

private def form_1100000000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000 mixed_1100000000000

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000) (cross:=mixed_1100000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000) (ps:=profiles) box_1100000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt121 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw119,pw61] (by decide +kernel) (gx:=gap68Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def pw538 := cornerPower qLo qHi (16606345/16777216:ℚ) (9839057775639,9839057775643) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (695159/16777216:ℚ) (64353799074,64353799079) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (15557769/16777216:ℚ) (8872718319223,8872718319233) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw118,pw118,![pw538,pw539,pw539,pw540]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw147.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001 : Fin 3 → ℚ := ![(5715/262144:ℚ), (-11433/131072:ℚ), (-954923/1048576:ℚ)]

private def mixed_1100000000001 : ℚ := (-18457/4096:ℚ)

private def form_1100000000001 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001 mixed_1100000000001

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001) (cross:=mixed_1100000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001) (ps:=profiles) box_1100000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt123 pt48 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw119,pw61] (by decide +kernel) (gx:=gap69Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def pw541 := cornerPower qLo qHi (33285509/33554432:ℚ) (9873270801527,9873270801531) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (2366075/33554432:ℚ) (149473703045,149473703052) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (793211/33554432:ℚ) (26441040624,26441040628) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (30664069/33554432:ℚ) (8669540816741,8669540816752) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw137,pw103,![pw541,pw542,pw543,pw544]⟩

private def shift_1100000000010 : Fin 3 → ℚ := ![(-166109/262144:ℚ), (117641/524288:ℚ), (-3836929/4194304:ℚ)]

private def mixed_1100000000010 : ℚ := (40485/8192:ℚ)

private def form_1100000000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000010 mixed_1100000000010

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010) (cross:=mixed_1100000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010) (ps:=profiles) box_1100000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt25 pt123 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw105,pw119,pw61] (by decide +kernel) (gx:=gap68Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def box_11000000000110 : RayRectangle := box_1100000000011.half true false

private def pw545 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (16555505/16777216:ℚ) (9791358171996,9791358172001) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (1008143/16777216:ℚ) (115997158091,115997158098) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (483855/16777216:ℚ) (36236843363,36236843368) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (15506929/16777216:ℚ) (8826807141460,8826807141470) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw137,pw545,![pw546,pw547,pw548,pw549]⟩

private def pw550 := cornerPower qLo qHi (16711355/16777216:ℚ) (9937851848758,9937851848761) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (852293/16777216:ℚ) (88889596450,88889596455) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (590149/16777216:ℚ) (49641824580,49641824585) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (15400635/16777216:ℚ) (8731102459474,8731102459485) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw118,pw545,![pw550,pw551,pw552,pw553]⟩

private def gap70Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw120.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000110 : Fin 3 → ℚ := ![(5515/262144:ℚ), (44419/131072:ℚ), (-484443/524288:ℚ)]

private def mixed_11000000000110 : ℚ := (-18357/4096:ℚ)

private def form_11000000000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000110 mixed_11000000000110

private theorem check_11000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000110) (cross:=mixed_11000000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000110) (ps:=profiles) box_11000000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt126 pt124 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw119,pw81] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_11000000000111 : RayRectangle := box_1100000000011.half true true

private def box_110000000001110 : RayRectangle := box_11000000000111.half false false

private def pw554 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (8317287/8388608:ℚ) (9865579988779,9865579988783) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (464537/8388608:ℚ) (101912117439,101912117445) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (267929/8388608:ℚ) (42600908001,42600908006) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (7727463/8388608:ℚ) (8779936721346,8779936721357) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw554,pw545,![pw555,pw556,pw557,pw558]⟩

private def pw559 := cornerPower qLo qHi (33452383/33554432:ℚ) (9951839475968,9951839475971) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (2199201/33554432:ℚ) (133113072130,133113072137) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (888481/33554432:ℚ) (31648481090,31648481094) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (30568799/33554432:ℚ) (8626888122192,8626888122204) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw554,pw103,![pw559,pw560,pw561,pw562]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw147.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw563 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap72Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw563.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw563 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001110 : Fin 3 → ℚ := ![(-429/65536:ℚ), (105117/262144:ℚ), (-15546437/16777216:ℚ)]

private def mixed_110000000001110 : ℚ := (-273/64:ℚ)

private def form_110000000001110 : CornerBilinear := cornerBilinearOf 2 shift_110000000001110 mixed_110000000001110

private theorem check_110000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001110) (cross:=mixed_110000000001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001110) (ps:=profiles) box_110000000001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt125 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw105,pw119,pw81] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_110000000001111 : RayRectangle := box_11000000000111.half false true

private def box_1100000000011110 : RayRectangle := box_110000000001111.half true false

private def pw564 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (33362893/33554432:ℚ) (9909676647519,9909676647522) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (2026547/33554432:ℚ) (116934179227,116934179234) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (977971/33554432:ℚ) (36847724389,36847724393) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (30741453/33554432:ℚ) (8704243000430,8704243000441) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw554,pw564,![pw565,pw566,pw567,pw568]⟩

private def pw569 := cornerPower qLo qHi (33520913/33554432:ℚ) (9984171738069,9984171738072) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (1868527/33554432:ℚ) (102815826027,102815826033) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (1082095/33554432:ℚ) (43256661201,43256661205) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (30637329/33554432:ℚ) (8657561393442,8657561393454) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw118,pw564,![pw569,pw570,pw571,pw572]⟩

private def pw573 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap73Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw573.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw573 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap74Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw563.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw563 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000011110 : Fin 3 → ℚ := ![(2129/65536:ℚ), (50701/131072:ℚ), (-3887255/4194304:ℚ)]

private def mixed_1100000000011110 : ℚ := (-2229/512:ℚ)

private def form_1100000000011110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000011110 mixed_1100000000011110

private theorem check_1100000000011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000011110) (cross:=mixed_1100000000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000011110) (ps:=profiles) box_1100000000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt130 pt127 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw119,pw81] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_1100000000011111 : RayRectangle := box_110000000001111.half true true

private theorem check_1100000000011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000011111) (main:=2) ![(323/131072:ℚ), (2507/262144:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001111 :=
  adaptiveCornerCheck_split box_110000000001111 true check_1100000000011110 check_1100000000011111

private theorem check_11000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000111 :=
  adaptiveCornerCheck_split box_11000000000111 false check_110000000001110 check_110000000001111

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_split box_1100000000011 true check_11000000000110 check_11000000000111

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def box_11000000001000 : RayRectangle := box_1100000000100.half false false

private def pw574 := cornerPower qLo qHi (16491627/16777216:ℚ) (9731547296443,9731547296448) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (547733/16777216:ℚ) (44106887558,44106887563) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (809877/16777216:ℚ) (81980873995,81980874001) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (15705195/16777216:ℚ) (9006347987571,9006347987581) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw118,pw137,![pw574,pw575,pw576,pw577]⟩

private def pw578 := cornerPower qLo qHi (8233835/8388608:ℚ) (9709150535273,9709150535278) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (154773/8388608:ℚ) (17851858043,17851858047) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (547989/8388608:ℚ) (132418696758,132418696765) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (7840619/8388608:ℚ) (8984582772292,8984582772301) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw545,pw3,![pw578,pw579,pw580,pw581]⟩

private def pw582 := cornerPower qLo qHi (16618115/16777216:ℚ) (9850112932783,9850112932787) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (421245/16777216:ℚ) (29091530081,29091530086) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (945533/16777216:ℚ) (104788435890,104788435896) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (15569539/16777216:ℚ) (8883359771617,8883359771627) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw545,pw137,![pw582,pw583,pw584,pw585]⟩

private def shift_11000000001000 : Fin 3 → ℚ := ![(-52177/131072:ℚ), (-23707/16384:ℚ), (-7529315/8388608:ℚ)]

private def mixed_11000000001000 : ℚ := (56761/2048:ℚ)

private def form_11000000001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000 mixed_11000000001000

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000) (cross:=mixed_11000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000) (ps:=profiles) box_11000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt132 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw105,pw61] (by decide +kernel) (gx:=gap70Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_11000000001001 : RayRectangle := box_1100000000100.half false true

private def box_110000000010010 : RayRectangle := box_11000000001001.half true false

private def pw586 := cornerPower qLo qHi (4137783/4194304:ℚ) (9787259289966,9787259289971) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (89289/4194304:ℚ) (22395538521,22395538525) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (253129/4194304:ℚ) (116795656372,116795656378) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (3908407/4194304:ℚ) (8941386253241,8941386253251) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw545,pw146,![pw586,pw587,pw588,pw589]⟩

private def pw590 := cornerPower qLo qHi (33319943/33554432:ℚ) (9889464411693,9889464411697) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (496633/33554432:ℚ) (12588425656,12588425660) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (2331641/33554432:ℚ) (146040603012,146040603020) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (30960647/33554432:ℚ) (8802816038536,8802816038546) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw103,pw146,![pw590,pw591,pw592,pw593]⟩

private def gap75Cap : ℚ := 4*(pw264.cert.values.hi)

private theorem gap75 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_uniform pw264 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010 : Fin 3 → ℚ := ![(995/8192:ℚ), (-73727/131072:ℚ), (-3866803/4194304:ℚ)]

private def mixed_110000000010010 : ℚ := (12625/2048:ℚ)

private def form_110000000010010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010 mixed_110000000010010

private theorem check_110000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010) (cross:=mixed_110000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010) (ps:=profiles) box_110000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt135 pt49 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw105,pw81] (by decide +kernel) (gx:=gap72Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_110000000010011 : RayRectangle := box_11000000001001.half true true

private def pw594 := cornerPower qLo qHi (33466675/33554432:ℚ) (9958579206963,9958579206967) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (612045/33554432:ℚ) (17530861088,17530861092) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (2184909/33554432:ℚ) (131744584856,131744584863) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (30845235/33554432:ℚ) (8750863407048,8750863407059) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw103,pw137,![pw594,pw595,pw596,pw597]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw265.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010011 : Fin 3 → ℚ := ![(57231/262144:ℚ), (8851/32768:ℚ), (-15576343/16777216:ℚ)]

private def mixed_110000000010011 : ℚ := (-6383/1024:ℚ)

private def form_110000000010011 : CornerBilinear := cornerBilinearOf 2 shift_110000000010011 mixed_110000000010011

private theorem check_110000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010011) (cross:=mixed_110000000010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010011) (ps:=profiles) box_110000000010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt134 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw105,pw81] (by decide +kernel) (gx:=gap72Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private theorem check_11000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_split box_11000000001001 true check_110000000010010 check_110000000010011

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 false check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def box_11000000001010 : RayRectangle := box_1100000000101.half false false

private def pw598 := cornerPower qLo qHi (16743315/16777216:ℚ) (9967992276476,9967992276479) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (558189/16777216:ℚ) (45448829784,45448829789) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (820333/16777216:ℚ) (83664757314,83664757319) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (15432595/16777216:ℚ) (8759838019555,8759838019566) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw545,pw118,![pw598,pw599,pw600,pw601]⟩

private def shift_11000000001010 : Fin 3 → ℚ := ![(7533/65536:ℚ), (18659/65536:ℚ), (-7756289/8388608:ℚ)]

private def mixed_11000000001010 : ℚ := (-5241/1024:ℚ)

private def form_11000000001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010 mixed_11000000001010

private theorem check_11000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010) (cross:=mixed_11000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010) (ps:=profiles) box_11000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt124 pt134 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw119,pw81] (by decide +kernel) (gx:=gap70Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_11000000001011 : RayRectangle := box_1100000000101.half false true

private def box_110000000010110 : RayRectangle := box_11000000001011.half true false

private def box_1100000000101100 : RayRectangle := box_110000000010110.half false false

private def pw602 := cornerPower qLo qHi (33364223/33554432:ℚ) (9910302787560,9910302787563) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (976641/33554432:ℚ) (36768331334,36768331338) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (1763073/33554432:ℚ) (93771922155,93771922161) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (31004927/33554432:ℚ) (8822778762278,8822778762288) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw545,pw554,![pw602,pw603,pw604,pw605]⟩

private def pw606 := cornerPower qLo qHi (33354407/33554432:ℚ) (9905681935384,9905681935388) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (724313/33554432:ℚ) (22894546364,22894546368) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (2035033/33554432:ℚ) (117711209745,117711209751) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (30995111/33554432:ℚ) (8818351981670,8818351981681) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw564,pw137,![pw606,pw607,pw608,pw609]⟩

private def pw610 := cornerPower qLo qHi (16744083/16777216:ℚ) (9968716966500,9968716966503) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (426349/16777216:ℚ) (29652184502,29652184507) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (950637/16777216:ℚ) (105686383390,105686383396) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (15433363/16777216:ℚ) (8760528964827,8760528964838) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw564,pw554,![pw610,pw611,pw612,pw613]⟩

private def shift_1100000000101100 : Fin 3 → ℚ := ![(24427/131072:ℚ), (37675/131072:ℚ), (-7781579/8388608:ℚ)]

private def mixed_1100000000101100 : ℚ := (-2883/512:ℚ)

private def form_1100000000101100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101100 mixed_1100000000101100

private theorem check_1100000000101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101100) (cross:=mixed_1100000000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101100) (ps:=profiles) box_1100000000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt139 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw119,pw81] (by decide +kernel) (gx:=gap74Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_1100000000101101 : RayRectangle := box_110000000010110.half false true

private def box_11000000001011010 : RayRectangle := box_1100000000101101.half true false

private def pw614 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (33422053/33554432:ℚ) (9937542226109,9937542226112) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (787739/33554432:ℚ) (26152519977,26152519981) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (1967387/33554432:ℚ) (111570131378,111570131385) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (30931685/33554432:ℚ) (8789768148610,8789768148621) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw564,pw614,![pw615,pw616,pw617,pw618]⟩

private def pw619 := cornerPower qLo qHi (33537429/33554432:ℚ) (9991969727567,9991969727570) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (672363/33554432:ℚ) (20347081938,20347081942) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (2114155/33554432:ℚ) (125047009750,125047009757) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (30784917/33554432:ℚ) (8723756484575,8723756484586) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw103,pw614,![pw619,pw620,pw621,pw622]⟩

private def pw623 := cornerPower (2-qHi) (2-qLo) (128/7:ℚ) (33405946333373,33405946334411) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (7/128:ℚ) (1/16:ℚ) pw623.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((7/128:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw623 (B:=(7/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw624 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap78Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw147.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001011010 : Fin 3 → ℚ := ![(7809/32768:ℚ), (9823/32768:ℚ), (-15607755/16777216:ℚ)]

private def mixed_11000000001011010 : ℚ := (-777/128:ℚ)

private def form_11000000001011010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001011010 mixed_11000000001011010

private theorem check_11000000001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001011010) (cross:=mixed_11000000001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001011010) (ps:=profiles) box_11000000001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt142 pt137 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw105,pw81] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private def box_11000000001011011 : RayRectangle := box_1100000000101101.half true true

private def box_110000000010110110 : RayRectangle := box_11000000001011011.half false false

private def pw625 := cornerPower qLo qHi (15/256:ℚ) (111452677240,111452677246) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (33480475/33554432:ℚ) (9965088521618,9965088521621) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (729317/33554432:ℚ) (23145745354,23145745358) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (2040037/33554432:ℚ) (118170296519,118170296526) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (30859035/33554432:ℚ) (8757069492080,8757069492091) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw625,pw614,![pw626,pw627,pw628,pw629]⟩

private def pw630 := cornerPower qLo qHi (16774033/16777216:ℚ) (9996993150895,9996993150898) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (396399/16777216:ℚ) (26419223740,26419223744) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (986223/16777216:ℚ) (112025190905,112025190911) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (15397777/16777216:ℚ) (8728534500395,8728534500406) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw625,pw554,![pw630,pw631,pw632,pw633]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (7/128:ℚ) (15/256:ℚ) pw623.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((7/128:ℚ):ℝ) ((15/256:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw623 (B:=(7/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw634 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap80Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (3/128:ℚ) pw634.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw634 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010110110 : Fin 3 → ℚ := ![(1813/8192:ℚ), (20115/65536:ℚ), (-974989/1048576:ℚ)]

private def mixed_110000000010110110 : ℚ := (-739/128:ℚ)

private def form_110000000010110110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010110110 mixed_110000000010110110

private theorem check_110000000010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010110110) (cross:=mixed_110000000010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010110110) (ps:=profiles) box_110000000010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt141 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw119,pw81] (by decide +kernel) (gx:=gap79Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_110000000010110111 : RayRectangle := box_11000000001011011.half false true

private theorem check_110000000010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010110111) (main:=2) ![(5599/524288:ℚ), (965/524288:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011011 :=
  adaptiveCornerCheck_split box_11000000001011011 false check_110000000010110110 check_110000000010110111

private theorem check_1100000000101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101101 :=
  adaptiveCornerCheck_split box_1100000000101101 true check_11000000001011010 check_11000000001011011

private theorem check_110000000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010110 :=
  adaptiveCornerCheck_split box_110000000010110 false check_1100000000101100 check_1100000000101101

private def box_110000000010111 : RayRectangle := box_11000000001011.half true true

private def box_1100000000101110 : RayRectangle := box_110000000010111.half false false

private def box_11000000001011100 : RayRectangle := box_1100000000101110.half true false

private def box_110000000010111000 : RayRectangle := box_11000000001011100.half false false

private def pw635 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (4178263/4194304:ℚ) (9939451386844,9939451386847) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (130729/4194304:ℚ) (40981708450,40981708454) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (212649/4194304:ℚ) (88609240493,88609240499) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (3866967/4194304:ℚ) (8791592765584,8791592765594) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw545,pw635,![pw636,pw637,pw638,pw639]⟩

private def pw640 := cornerPower qLo qHi (13/256:ℚ) (88835878933,88835878939) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (33426875/33554432:ℚ) (9939814760094,9939814760097) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (913989/33554432:ℚ) (33100651118,33100651123) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (1831493/33554432:ℚ) (99604766881,99604766887) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (30936507/33554432:ℚ) (8791940048681,8791940048691) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw640,pw554,![pw641,pw642,pw643,pw644]⟩

private def pw645 := cornerPower qLo qHi (33490117/33554432:ℚ) (9969637482969,9969637482972) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (981819/33554432:ℚ) (37077782731,37077782735) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (1768251/33554432:ℚ) (94208796262,94208796268) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (30868677/33554432:ℚ) (8761406620274,8761406620285) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw640,pw635,![pw645,pw646,pw647,pw648]⟩

private def gap81Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (13/256:ℚ) pw563.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((13/256:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw563 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap82Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw573.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw573 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010111000 : Fin 3 → ℚ := ![(5525/32768:ℚ), (19987/65536:ℚ), (-15561889/16777216:ℚ)]

private def mixed_110000000010111000 : ℚ := (-1361/256:ℚ)

private def form_110000000010111000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010111000 mixed_110000000010111000

private theorem check_110000000010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010111000) (cross:=mixed_110000000010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010111000) (ps:=profiles) box_110000000010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt146 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw119,pw81] (by decide +kernel) (gx:=gap81Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private def box_110000000010111001 : RayRectangle := box_11000000001011100.half false true

private def box_1100000000101110010 : RayRectangle := box_110000000010111001.half true false

private def pw649 := cornerPower qLo qHi (13/512:ℚ) (29611959643,29611959648) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (33458673/33554432:ℚ) (9954805466917,9954805466920) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (947727/33554432:ℚ) (35058026703,35058026708) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (1799695/33554432:ℚ) (96877815880,96877815886) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (30902769/33554432:ℚ) (8776748110021,8776748110031) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw640,pw649,![pw650,pw651,pw652,pw653]⟩

private def pw654 := cornerPower qLo qHi (16760333/16777216:ℚ) (9984055134669,9984055134672) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (442867/16777216:ℚ) (31493531902,31493531907) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (934387/16777216:ℚ) (102837368389,102837368396) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (15416845/16777216:ℚ) (8745672679883,8745672679893) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw564,pw649,![pw654,pw655,pw656,pw657]⟩

private def pw658 := cornerPower (2-qHi) (2-qLo) (256/13:ℚ) (34449397407573,34449397408670) (by decide +kernel)

private def gap83Cap : ℚ := cornerBlendUpper qHi (13/256:ℚ) (7/128:ℚ) pw658.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((13/256:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw658 (B:=(13/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw659 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap84Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (13/512:ℚ) pw573.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((13/512:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw573 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101110010 : Fin 3 → ℚ := ![(12669/65536:ℚ), (631/2048:ℚ), (-3895203/4194304:ℚ)]

private def mixed_1100000000101110010 : ℚ := (-351/64:ℚ)

private def form_1100000000101110010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101110010 mixed_1100000000101110010

private theorem check_1100000000101110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101110010) (cross:=mixed_1100000000101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101110010) (ps:=profiles) box_1100000000101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt149 pt141 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw119,pw81] (by decide +kernel) (gx:=gap83Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel) hx hy)

private def box_1100000000101110011 : RayRectangle := box_110000000010111001.half true true

private theorem check_1100000000101110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101110011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101110011) (main:=2) ![⟨(94311922671,94311922676),
    (1749383462102,1749383462160),
    (1826887690105,1826887690165)⟩,⟨(31437307556,31437307560),
    (1166255641400,1166255641449),
    (1217925126736,1217925126785)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8775602511205,8775602511216),
    (9511646768878,9511646768889),
    (9547114484843,9547114484855)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010111001 :=
  adaptiveCornerCheck_split box_110000000010111001 true check_1100000000101110010 check_1100000000101110011

private theorem check_11000000001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011100 :=
  adaptiveCornerCheck_split box_11000000001011100 false check_110000000010111000 check_110000000010111001

private def box_11000000001011101 : RayRectangle := box_1100000000101110.half true true

private def box_110000000010111010 : RayRectangle := box_11000000001011101.half false false

private def box_1100000000101110100 : RayRectangle := box_110000000010111010.half false false

private def pw660 := cornerPower qLo qHi (25/512:ℚ) (83481683694,83481683700) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (33458275/33554432:ℚ) (9954617784055,9954617784058) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (1013661/33554432:ℚ) (39001688059,39001688064) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (1734557/33554432:ℚ) (91379454214,91379454220) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (30902371/33554432:ℚ) (8776568951831,8776568951841) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw660,pw635,![pw661,pw662,pw663,pw664]⟩

private def pw665 := cornerPower qLo qHi (33519461/33554432:ℚ) (9983486287234,9983486287237) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (1083547/33554432:ℚ) (43348694204,43348694208) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (1673371/33554432:ℚ) (86323481885,86323481890) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (30832485/33554432:ℚ) (8745130967464,8745130967475) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw660,pw118,![pw665,pw666,pw667,pw668]⟩

private def gap85Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (25/512:ℚ) pw563.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((25/512:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw563 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw669 := cornerPower (2-qHi) (2-qLo) (256/7:ℚ) (44541261777816,44541261779528) (by decide +kernel)

private def gap86Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (1/32:ℚ) pw669.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw669 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101110100 : Fin 3 → ℚ := ![(5217/32768:ℚ), (10425/32768:ℚ), (-7781991/8388608:ℚ)]

private def mixed_1100000000101110100 : ℚ := (-165/32:ℚ)

private def form_1100000000101110100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101110100 mixed_1100000000101110100

private theorem check_1100000000101110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101110100) (cross:=mixed_1100000000101110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101110100) (ps:=profiles) box_1100000000101110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt138 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw119,pw81] (by decide +kernel) (gx:=gap85Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel) hx hy)

private def box_1100000000101110101 : RayRectangle := box_110000000010111010.half false true

private theorem check_1100000000101110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101110101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000101110101) (main:=2) ![(8365/1048576:ℚ), (827/262144:ℚ), (1:ℚ)] ![(9361/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010111010 :=
  adaptiveCornerCheck_split box_110000000010111010 false check_1100000000101110100 check_1100000000101110101

private def box_110000000010111011 : RayRectangle := box_11000000001011101.half false true

private theorem check_110000000010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010111011) (main:=2) ![(4453/524288:ℚ), (827/262144:ℚ), (1:ℚ)] ![(5263/524288:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011101 :=
  adaptiveCornerCheck_split box_11000000001011101 false check_110000000010111010 check_110000000010111011

private theorem check_1100000000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101110 :=
  adaptiveCornerCheck_split box_1100000000101110 true check_11000000001011100 check_11000000001011101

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

private def box_1100000000110000 : RayRectangle := box_110000000011000.half true false

private def pw670 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (33320025/33554432:ℚ) (9889502986315,9889502986319) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (1545127/33554432:ℚ) (76075493467,76075493473) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (1282983/33554432:ℚ) (56659104677,56659104682) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (30960729/33554432:ℚ) (8802852991117,8802852991127) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw118,pw670,![pw671,pw672,pw673,pw674]⟩

private def pw675 := cornerPower qLo qHi (33352141/33554432:ℚ) (9904615335769,9904615335773) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (1250867/33554432:ℚ) (54427657139,54427657144) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (1513011/33554432:ℚ) (73584543142,73584543147) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (30992845/33554432:ℚ) (8817330186504,8817330186514) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw670,pw118,![pw675,pw676,pw677,pw678]⟩

private def pw679 := cornerPower qLo qHi (16732151/16777216:ℚ) (9957460046038,9957460046042) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (700425/16777216:ℚ) (65128171801,65128171807) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (15421431/16777216:ℚ) (8749796393881,8749796393891) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw670,pw670,![pw679,pw680,pw680,pw681]⟩

private def gap87Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw120.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000110000 : Fin 3 → ℚ := ![(10925/131072:ℚ), (43041/131072:ℚ), (-7762773/8388608:ℚ)]

private def mixed_1100000000110000 : ℚ := (-2413/512:ℚ)

private def form_1100000000110000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000110000 mixed_1100000000110000

private theorem check_1100000000110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000110000) (cross:=mixed_1100000000110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000110000) (ps:=profiles) box_1100000000110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw119,pw81] (by decide +kernel) (gx:=gap87Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_1100000000110001 : RayRectangle := box_110000000011000.half true true

private def box_11000000001100010 : RayRectangle := box_1100000000110001.half false false

private def pw682 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (16696379/16777216:ℚ) (9923740068202,9923740068206) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (736197/16777216:ℚ) (70478302832,70478302837) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (670661/16777216:ℚ) (60796521934,60796521939) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (15451195/16777216:ℚ) (8776577504578,8776577504589) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw682,pw670,![pw683,pw684,pw685,pw686]⟩

private def pw687 := cornerPower qLo qHi (33497763/33554432:ℚ) (9973245303996,9973245304000) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (1629533/33554432:ℚ) (82766729115,82766729120) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (1236317/33554432:ℚ) (53427638598,53427638603) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (30745251/33554432:ℚ) (8705947497507,8705947497519) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw682,pw545,![pw687,pw688,pw689,pw690]⟩

private def gap88Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw120.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw691 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap89Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw691.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw691 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001100010 : Fin 3 → ℚ := ![(4403/65536:ℚ), (46947/131072:ℚ), (-485635/524288:ℚ)]

private def mixed_11000000001100010 : ℚ := (-145/32:ℚ)

private def form_11000000001100010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001100010 mixed_11000000001100010

private theorem check_11000000001100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001100010) (cross:=mixed_11000000001100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001100010) (ps:=profiles) box_11000000001100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt127 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw119,pw81] (by decide +kernel) (gx:=gap88Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_11000000001100011 : RayRectangle := box_1100000000110001.half false true

private theorem check_11000000001100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001100011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001100011) (main:=2) ![(4945/1048576:ℚ), (5853/1048576:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110001 :=
  adaptiveCornerCheck_split box_1100000000110001 false check_11000000001100010 check_11000000001100011

private theorem check_110000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011000 :=
  adaptiveCornerCheck_split box_110000000011000 true check_1100000000110000 check_1100000000110001

private def box_110000000011001 : RayRectangle := box_11000000001100.half false true

private def box_1100000000110010 : RayRectangle := box_110000000011001.half true false

private def box_11000000001100100 : RayRectangle := box_1100000000110010.half false false

private def pw692 := cornerPower qLo qHi (11/256:ℚ) (68170788409,68170788415) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (16710007/16777216:ℚ) (9936581334654,9936581334658) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (591497/16777216:ℚ) (49821664002,49821664006) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (788105/16777216:ℚ) (78515344458,78515344464) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (15464823/16777216:ℚ) (8788849812451,8788849812462) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw692,pw118,![pw693,pw694,pw695,pw696]⟩

private def pw697 := cornerPower qLo qHi (8383661/8388608:ℚ) (9990654639049,9990654639052) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (332627/8388608:ℚ) (60021481069,60021481074) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (365395/8388608:ℚ) (69659646022,69659646028) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (7695533/8388608:ℚ) (8722505654697,8722505654708) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw692,pw670,![pw697,pw698,pw699,pw700]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (11/256:ℚ) pw691.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((11/256:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw691 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001100100 : Fin 3 → ℚ := ![(7539/65536:ℚ), (43601/131072:ℚ), (-15546311/16777216:ℚ)]

private def mixed_11000000001100100 : ℚ := (-2469/512:ℚ)

private def form_11000000001100100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001100100 mixed_11000000001100100

private theorem check_11000000001100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001100100) (cross:=mixed_11000000001100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001100100) (ps:=profiles) box_11000000001100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt155 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw119,pw81] (by decide +kernel) (gx:=gap90Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_11000000001100101 : RayRectangle := box_1100000000110010.half false true

private def box_110000000011001010 : RayRectangle := box_11000000001100101.half true false

private def pw701 := cornerPower qLo qHi (8369489/8388608:ℚ) (9963900218732,9963900218735) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (314031/8388608:ℚ) (54790650493,54790650498) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (379567/8388608:ℚ) (73990184651,73990184657) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (7714129/8388608:ℚ) (8755936535555,8755936535566) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw692,pw682,![pw701,pw702,pw703,pw704]⟩

private def pw705 := cornerPower qLo qHi (33545841/33554432:ℚ) (9995942296638,9995942296641) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (1188239/33554432:ℚ) (50172224226,50172224231) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (1581455/33554432:ℚ) (78929847029,78929847035) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (30793329/33554432:ℚ) (8727534976593,8727534976604) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw545,pw682,![pw705,pw706,pw707,pw708]⟩

private def pw709 := cornerPower (2-qHi) (2-qLo) (256/11:ℚ) (36922651151188,36922651152430) (by decide +kernel)

private def gap91Cap : ℚ := cornerBlendUpper qHi (11/256:ℚ) (3/64:ℚ) pw709.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((11/256:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw709 (B:=(11/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000011001010 : Fin 3 → ℚ := ![(567/4096:ℚ), (21553/65536:ℚ), (-7779079/8388608:ℚ)]

private def mixed_110000000011001010 : ℚ := (-1269/256:ℚ)

private def form_110000000011001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000011001010 mixed_110000000011001010

private theorem check_110000000011001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011001010) (cross:=mixed_110000000011001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011001010) (ps:=profiles) box_110000000011001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt160 pt138 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw119,pw119,pw81] (by decide +kernel) (gx:=gap91Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private def box_110000000011001011 : RayRectangle := box_11000000001100101.half true true

private theorem check_110000000011001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000011001011) (main:=2) ![(6817/1048576:ℚ), (4945/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (6179/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001100101 :=
  adaptiveCornerCheck_split box_11000000001100101 true check_110000000011001010 check_110000000011001011

private theorem check_1100000000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000110010 :=
  adaptiveCornerCheck_split box_1100000000110010 false check_11000000001100100 check_11000000001100101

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

private def pw710 := cornerPower qLo qHi (33203743/33554432:ℚ) (9834857172360,9834857172364) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (3496417/33554432:ℚ) (277565867527,277565867537) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (350689/33554432:ℚ) (7252075203,7252075207) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (30058015/33554432:ℚ) (8399535779251,8399535779264) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw3,pw247,![pw710,pw711,pw712,pw713]⟩

private def pw714 := cornerPower qLo qHi (33114135/33554432:ℚ) (9792822881537,9792822881541) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (2537449/33554432:ℚ) (166992984825,166992984833) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (702441/33554432:ℚ) (21808510491,21808510495) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (30754839/33554432:ℚ) (8710251025446,8710251025457) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw146,pw103,![pw714,pw715,pw716,pw717]⟩

private def pw718 := cornerPower qLo qHi (16698501/16777216:ℚ) (9925739163972,9925739163976) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (1651579/16777216:ℚ) (253645518308,253645518317) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (209787/16777216:ℚ) (9636278901,9636278904) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (14994565/16777216:ℚ) (8369046486609,8369046486622) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw146,pw247,![pw718,pw719,pw720,pw721]⟩

private def shift_11000000010000 : Fin 3 → ℚ := ![(-10137/131072:ℚ), (258771/524288:ℚ), (-1953747/2097152:ℚ)]

private def mixed_11000000010000 : ℚ := (-8675/2048:ℚ)

private def form_11000000010000 : CornerBilinear := cornerBilinearOf 2 shift_11000000010000 mixed_11000000010000

private theorem check_11000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000010000) (cross:=mixed_11000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000010000) (ps:=profiles) box_11000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt162 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw104,pw120,pw81] (by decide +kernel) (gx:=gap75Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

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

private def box_1100000010000000 : RayRectangle := box_110000001000000.half true false

private def pw722 := cornerPower qLo qHi (16621895/16777216:ℚ) (9853664329036,9853664329040) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (220857/16777216:ℚ) (10454558296,10454558300) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (1203897/16777216:ℚ) (153672430649,153672430657) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (15507783/16777216:ℚ) (8827577622040,8827577622050) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw103,pw264,![pw722,pw723,pw724,pw725]⟩

private def pw726 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (1041851/1048576:ℚ) (9898539915611,9898539915614) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (6725/1048576:ℚ) (3344441835,3344441838) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (88645/1048576:ℚ) (199260561337,199260561345) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (959931/1048576:ℚ) (8693627000299,8693627000311) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw726,pw3,![pw727,pw728,pw729,pw730]⟩

private def pw731 := cornerPower qLo qHi (16713007/16777216:ℚ) (9939408970053,9939408970056) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (129745/16777216:ℚ) (4499319134,4499319137) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (1374929/16777216:ℚ) (189685414131,189685414139) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (15336751/16777216:ℚ) (8673768225179,8673768225190) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw726,pw264,![pw731,pw732,pw733,pw734]⟩

private def gap92Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw119.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap93Cap : ℚ := 4*(pw624.cert.values.hi)

private theorem gap93 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_uniform pw624 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000010000000 : Fin 3 → ℚ := ![(22139/65536:ℚ), (10967/32768:ℚ), (-3923519/4194304:ℚ)]

private def mixed_1100000010000000 : ℚ := (-2159/256:ℚ)

private def form_1100000010000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000010000000 mixed_1100000010000000

private theorem check_1100000010000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010000000) (cross:=mixed_1100000010000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010000000) (ps:=profiles) box_1100000010000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt165 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw105,pw81] (by decide +kernel) (gx:=gap92Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

private def box_1100000010000001 : RayRectangle := box_110000001000000.half true true

private def pw735 := cornerPower qLo qHi (16755139/16777216:ℚ) (9979151637864,9979151637867) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (153149/16777216:ℚ) (5851960698,5851960701) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (1332797/16777216:ℚ) (180555683160,180555683168) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (15313347/16777216:ℚ) (8652798651311,8652798651323) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw726,pw146,![pw735,pw736,pw737,pw738]⟩

private def pw739 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap94Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw739.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw739 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000010000001 : Fin 3 → ℚ := ![(88031/262144:ℚ), (21827/65536:ℚ), (-15693969/16777216:ℚ)]

private def mixed_1100000010000001 : ℚ := (-8111/1024:ℚ)

private def form_1100000010000001 : CornerBilinear := cornerBilinearOf 2 shift_1100000010000001 mixed_1100000010000001

private theorem check_1100000010000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010000001) (cross:=mixed_1100000010000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010000001) (ps:=profiles) box_1100000010000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt136 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw105,pw81] (by decide +kernel) (gx:=gap92Cap) (gy:=gap94Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) hp (by decide +kernel) hx hy)

private theorem check_110000001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000000 :=
  adaptiveCornerCheck_split box_110000001000000 true check_1100000010000000 check_1100000010000001

private def box_110000001000001 : RayRectangle := box_11000000100000.half false true

private def box_1100000010000010 : RayRectangle := box_110000001000001.half true false

private def box_11000000100000100 : RayRectangle := box_1100000010000010.half false false

private def pw740 := cornerPower qLo qHi (11/128:ℚ) (204512365231,204512365239) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (16706219/16777216:ℚ) (9933011397876,9933011397880) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (70997/16777216:ℚ) (1730307798,1730307801) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (1512789/16777216:ℚ) (220702293774,220702293783) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (15264427/16777216:ℚ) (8609027723026,8609027723038) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw740,pw3,![pw741,pw742,pw743,pw744]⟩

private def pw745 := cornerPower qLo qHi (16752233/16777216:ℚ) (9976408559867,9976408559870) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (90519/16777216:ℚ) (2542942335,2542942338) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (1466775/16777216:ℚ) (210157454118,210157454127) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (15244905/16777216:ℚ) (8591583389222,8591583389234) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw740,pw264,![pw745,pw746,pw747,pw748]⟩

private def pw749 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def gap95Cap : ℚ := cornerBlendUpper qHi (5/64:ℚ) (11/128:ℚ) pw749.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((5/64:ℚ):ℝ) ((11/128:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw749 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100000100 : Fin 3 → ℚ := ![(28933/65536:ℚ), (15607/32768:ℚ), (-3957489/4194304:ℚ)]

private def mixed_11000000100000100 : ℚ := (-2623/256:ℚ)

private def form_11000000100000100 : CornerBilinear := cornerBilinearOf 2 shift_11000000100000100 mixed_11000000100000100

private theorem check_11000000100000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100000100) (cross:=mixed_11000000100000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100000100) (ps:=profiles) box_11000000100000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt166 pt167 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw105,pw81] (by decide +kernel) (gx:=gap95Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

private def box_11000000100000101 : RayRectangle := box_1100000010000010.half false true

private theorem check_11000000100000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000100000101) (main:=2) ![(20667/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000010000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000010 :=
  adaptiveCornerCheck_split box_1100000010000010 false check_11000000100000100 check_11000000100000101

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

private def box_11000000100001000 : RayRectangle := box_1100000010000100.half true false

private def pw750 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (33394207/33554432:ℚ) (9924422589140,9924422589144) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (553441/33554432:ℚ) (14945874391,14945874395) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (2257377/33554432:ℚ) (138737181774,138737181781) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (30903839/33554432:ℚ) (8777229773154,8777229773164) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw103,pw750,![pw751,pw752,pw753,pw754]⟩

private def pw755 := cornerPower qLo qHi (9/128:ℚ) (148795504765,148795504772) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (16709405/16777216:ℚ) (9936013958255,9936013958259) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (198883/16777216:ℚ) (8854590639,8854590642) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (1247459/16777216:ℚ) (162578437361,162578437369) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (15398685/16777216:ℚ) (8729350322818,8729350322829) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw755,pw146,![pw756,pw757,pw758,pw759]⟩

private def pw760 := cornerPower qLo qHi (33496725/33554432:ℚ) (9972755487842,9972755487845) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (450923/33554432:ℚ) (10802117368,10802117372) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (2417003/33554432:ℚ) (154605026308,154605026315) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (30744213/33554432:ℚ) (8705481643262,8705481643273) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw755,pw750,![pw760,pw761,pw762,pw763]⟩

private def gap96Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (9/128:ℚ) pw119.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((9/128:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap97Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw265.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100001000 : Fin 3 → ℚ := ![(39507/131072:ℚ), (5/16:ℚ), (-15661679/16777216:ℚ)]

private def mixed_11000000100001000 : ℚ := (-3651/512:ℚ)

private def form_11000000100001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000100001000 mixed_11000000100001000

private theorem check_11000000100001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100001000) (cross:=mixed_11000000100001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100001000) (ps:=profiles) box_11000000100001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt171 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw105,pw81] (by decide +kernel) (gx:=gap96Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_11000000100001001 : RayRectangle := box_1100000010000100.half true true

private def box_110000001000010010 : RayRectangle := box_11000000100001001.half false false

private def pw764 := cornerPower qLo qHi (17/256:ℚ) (135908106450,135908106457) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (16723155/16777216:ℚ) (9948976118872,9948976118875) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (250669/16777216:ℚ) (12777971656,12777971660) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (1168173/16777216:ℚ) (146507957831,146507957838) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (15412435/16777216:ℚ) (8741707901141,8741707901152) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw764,pw750,![pw765,pw766,pw767,pw768]⟩

private def pw769 := cornerPower qLo qHi (8380121/8388608:ℚ) (9983969216696,9983969216699) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (139559/8388608:ℚ) (15151631771,15151631775) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (565543/8388608:ℚ) (139204557366,139204557373) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (7691993/8388608:ℚ) (8716146983489,8716146983500) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw764,pw137,![pw769,pw770,pw771,pw772]⟩

private def gap98Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (17/256:ℚ) pw119.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((17/256:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw773 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap99Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw773.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw773 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001000010010 : Fin 3 → ℚ := ![(18551/65536:ℚ), (5091/16384:ℚ), (-15647827/16777216:ℚ)]

private def mixed_110000001000010010 : ℚ := (-853/128:ℚ)

private def form_110000001000010010 : CornerBilinear := cornerBilinearOf 2 shift_110000001000010010 mixed_110000001000010010

private theorem check_110000001000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000010010) (cross:=mixed_110000001000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000010010) (ps:=profiles) box_110000001000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt137 pt174 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw105,pw81] (by decide +kernel) (gx:=gap98Cap) (gy:=gap99Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) hp (by decide +kernel) hx hy)

private def box_110000001000010011 : RayRectangle := box_11000000100001001.half false true

private def box_1100000010000100110 : RayRectangle := box_110000001000010011.half true false

private def pw774 := cornerPower qLo qHi (7/512:ℚ) (11100880060,11100880063) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (16741813/16777216:ℚ) (9966575035260,9966575035264) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (264779/16777216:ℚ) (13936603345,13936603348) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (1149515/16777216:ℚ) (142816481886,142816481893) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (15398325/16777216:ℚ) (8729026865627,8729026865638) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw764,pw774,![pw775,pw776,pw777,pw778]⟩

private def pw779 := cornerPower qLo qHi (16767469/16777216:ℚ) (9990793464048,9990793464052) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (239123/16777216:ℚ) (11857770294,11857770298) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (1189395/16777216:ℚ) (150748829357,150748829365) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (15358445/16777216:ℚ) (8693222393845,8693222393856) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw755,pw774,![pw779,pw780,pw781,pw782]⟩

private def pw783 := cornerPower (2-qHi) (2-qLo) (256/17:ℚ) (30819632056838,30819632057732) (by decide +kernel)

private def gap100Cap : ℚ := cornerBlendUpper qHi (17/256:ℚ) (9/128:ℚ) pw783.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((17/256:ℚ):ℝ) ((9/128:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw783 (B:=(17/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap101Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (7/512:ℚ) pw773.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw773 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000010000100110 : Fin 3 → ℚ := ![(20503/65536:ℚ), (10701/32768:ℚ), (-15679637/16777216:ℚ)]

private def mixed_1100000010000100110 : ℚ := (-897/128:ℚ)

private def form_1100000010000100110 : CornerBilinear := cornerBilinearOf 2 shift_1100000010000100110 mixed_1100000010000100110

private theorem check_1100000010000100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010000100110) (cross:=mixed_1100000010000100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010000100110) (ps:=profiles) box_1100000010000100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt174 pt176 pt173 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw105,pw81] (by decide +kernel) (gx:=gap100Cap) (gy:=gap101Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) hp (by decide +kernel) hx hy)

private def box_1100000010000100111 : RayRectangle := box_110000001000010011.half true true

private theorem check_1100000010000100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000100111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000010000100111) (main:=2) ![(13681/1048576:ℚ), (1091/1048576:ℚ), (1:ℚ)] ![(7835/524288:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000001000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000010011 :=
  adaptiveCornerCheck_split box_110000001000010011 true check_1100000010000100110 check_1100000010000100111

private theorem check_11000000100001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001001 :=
  adaptiveCornerCheck_split box_11000000100001001 false check_110000001000010010 check_110000001000010011

private theorem check_1100000010000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010000100 :=
  adaptiveCornerCheck_split box_1100000010000100 true check_11000000100001000 check_11000000100001001

private def box_1100000010000101 : RayRectangle := box_110000001000010.half false true

private def box_11000000100001010 : RayRectangle := box_1100000010000101.half true false

private def box_110000001000010100 : RayRectangle := box_11000000100001010.half false false

private def pw784 := cornerPower qLo qHi (19/256:ℚ) (162108753883,162108753890) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (33465513/33554432:ℚ) (9958031175459,9958031175463) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (351063/33554432:ℚ) (7264337341,7264337344) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (2579287/33554432:ℚ) (171378043749,171378043757) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (30713001/33554432:ℚ) (8691478000586,8691478000598) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw784,pw146,![pw785,pw786,pw787,pw788]⟩

private def pw789 := cornerPower qLo qHi (33545383/33554432:ℚ) (9995725991024,9995725991027) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (402265/33554432:ℚ) (9013851084,9013851088) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (2499417/33554432:ℚ) (163043349186,163043349193) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (30661799/33554432:ℚ) (8668523627501,8668523627512) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw784,pw750,![pw789,pw790,pw791,pw792]⟩

private def pw793 := cornerPower (2-qHi) (2-qLo) (128/9:ℚ) (30097105556683,30097105557538) (by decide +kernel)

private def gap102Cap : ℚ := cornerBlendUpper qHi (9/128:ℚ) (19/256:ℚ) pw793.cert.values.hi

private theorem gap102 : MomentBlendGap criticalQ ((9/128:ℚ):ℝ) ((19/256:ℚ):ℝ) (gap102Cap:ℝ) :=
  momentBlendGap_rational_separated pw793 (B:=(9/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001000010100 : Fin 3 → ℚ := ![(22743/65536:ℚ), (22811/65536:ℚ), (-7857745/8388608:ℚ)]

private def mixed_110000001000010100 : ℚ := (-1955/256:ℚ)

private def form_110000001000010100 : CornerBilinear := cornerBilinearOf 2 shift_110000001000010100 mixed_110000001000010100

private theorem check_110000001000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000010100) (cross:=mixed_110000001000010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000010100) (ps:=profiles) box_110000001000010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt172 pt173 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw105,pw81] (by decide +kernel) (gx:=gap102Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_110000001000010101 : RayRectangle := box_11000000100001010.half false true

private theorem check_110000001000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001000010101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000001000010101) (main:=2) ![(8173/524288:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(18515/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000100001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100001010 :=
  adaptiveCornerCheck_split box_11000000100001010 false check_110000001000010100 check_110000001000010101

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

private def box_1100000010010000 : RayRectangle := box_110000001001000.half false false

private def box_11000000100100000 : RayRectangle := box_1100000010010000.half true false

private def box_110000001001000000 : RayRectangle := box_11000000100100000.half false false

private def box_1100000010010000000 : RayRectangle := box_110000001001000000.half true false

private def box_11000000100100000000 : RayRectangle := box_1100000010010000000.half false false

private def pw794 := cornerPower qLo qHi (9/512:ℚ) (16532833861,16532833865) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (16751131/16777216:ℚ) (9975368415189,9975368415192) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (320997/16777216:ℚ) (18909821963,18909821967) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (1074661/16777216:ℚ) (128359798745,128359798752) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (15407643/16777216:ℚ) (8737400440315,8737400440326) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw103,pw794,![pw795,pw796,pw797,pw798]⟩

private def pw799 := cornerPower qLo qHi (33/512:ℚ) (129627265322,129627265329) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (16746889/16777216:ℚ) (9971364892484,9971364892488) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (292471/16777216:ℚ) (16316468483,16316468487) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (1111671/16777216:ℚ) (135436451060,135436451067) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (15403401/16777216:ℚ) (8733588020534,8733588020545) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw799,pw137,![pw800,pw801,pw802,pw803]⟩

private def pw804 := cornerPower qLo qHi (16764887/16777216:ℚ) (9988355158441,9988355158444) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (307241/16777216:ℚ) (17641625339,17641625343) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (1093673/16777216:ℚ) (131977563211,131977563218) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (15388631/16777216:ℚ) (8720318545740,8720318545751) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw799,pw794,![pw804,pw805,pw806,pw807]⟩

private def gap103Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (33/512:ℚ) pw119.cert.values.hi

private theorem gap103 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((33/512:ℚ):ℝ) (gap103Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap104Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (9/512:ℚ) pw147.cert.values.hi

private theorem gap104 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap104Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100100000000 : Fin 3 → ℚ := ![(8937/32768:ℚ), (10269/32768:ℚ), (-15642171/16777216:ℚ)]

private def mixed_11000000100100000000 : ℚ := (-409/64:ℚ)

private def form_11000000100100000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000100100000000 mixed_11000000100100000000

private theorem check_11000000100100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100100000000) (cross:=mixed_11000000100100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100100000000) (ps:=profiles) box_11000000100100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt180 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw120,pw105,pw81] (by decide +kernel) (gx:=gap103Cap) (gy:=gap104Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) hp (by decide +kernel) hx hy)

private def box_11000000100100000001 : RayRectangle := box_1100000010010000000.half false true

private theorem check_11000000100100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100100000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000100100000001) (main:=2) ![(13043/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(14315/1048576:ℚ), (873/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000010010000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010010000000 :=
  adaptiveCornerCheck_split box_1100000010010000000 false check_11000000100100000000 check_11000000100100000001

private def box_1100000010010000001 : RayRectangle := box_110000001001000000.half true true

private theorem check_1100000010010000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010010000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000010010000001) (main:=2) ![(97/8192:ℚ), (1631/1048576:ℚ), (1:ℚ)] ![(14315/1048576:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000001001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001000000 :=
  adaptiveCornerCheck_split box_110000001001000000 true check_1100000010010000000 check_1100000010010000001

private def box_110000001001000001 : RayRectangle := box_11000000100100000.half false true

private theorem check_110000001001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000001001000001) (main:=2) ![(13681/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(7835/524288:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000100100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100100000 :=
  adaptiveCornerCheck_split box_11000000100100000 false check_110000001001000000 check_110000001001000001

private def box_11000000100100001 : RayRectangle := box_1100000010010000.half true true

private theorem check_11000000100100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000100100001) (main:=2) ![(97/8192:ℚ), (965/524288:ℚ), (1:ℚ)] ![(7835/524288:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000010010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010010000 :=
  adaptiveCornerCheck_split box_1100000010010000 true check_11000000100100000 check_11000000100100001

private def box_1100000010010001 : RayRectangle := box_110000001001000.half false true

private theorem check_1100000010010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010010001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000010010001) (main:=2) ![(14991/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(18515/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001001000 :=
  adaptiveCornerCheck_split box_110000001001000 false check_1100000010010000 check_1100000010010001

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

def weights : Fin 6 → Fin 4 → ℚ := ![![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)], ![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)], ![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)], ![(3941827953/8388608000:ℚ), (797565953/2097152000:ℚ), (251303247/1677721600:ℚ)], ![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)], ![(2002933437/4194304000:ℚ), (3126155031/8388608000:ℚ), (251317219/1677721600:ℚ)], ![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)], ![(2004147747/4194304000:ℚ), (1591162461/4194304000:ℚ), (4679639/32768000:ℚ)]]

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


end HlawkaLowerHigh20QuadraticMixedChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(41/288:ℚ), (2987/7920:ℚ), (2537/5280:ℚ), (0:ℚ)], ![(451/3200:ℚ), (2987/8000:ℚ), (7611/16000:ℚ), (1/100:ℚ)], ![(41/288:ℚ), (11719/31680:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(451/3200:ℚ), (11719/32000:ℚ), (15451/32000:ℚ), (1/100:ℚ)], ![(1427/10560:ℚ), (2987/7920:ℚ), (15451/31680:ℚ), (0:ℚ)], ![(4281/32000:ℚ), (2987/8000:ℚ), (15451/32000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(2537/5280:ℚ), (2987/7920:ℚ), (41/288:ℚ)], ![(3941827953/8388608000:ℚ), (797565953/2097152000:ℚ), (251303247/1677721600:ℚ)], ![(15451/31680:ℚ), (11719/31680:ℚ), (41/288:ℚ)], ![(2002933437/4194304000:ℚ), (3126155031/8388608000:ℚ), (251317219/1677721600:ℚ)], ![(15451/31680:ℚ), (2987/7920:ℚ), (1427/10560:ℚ)], ![(2004147747/4194304000:ℚ), (1591162461/4194304000:ℚ), (4679639/32768000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh20QuadraticMixedChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

