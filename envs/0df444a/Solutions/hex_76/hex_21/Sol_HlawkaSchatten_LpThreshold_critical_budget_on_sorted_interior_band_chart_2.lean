-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_on_sorted_interior_band_chart_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T12:48:39.021161+00:00
-- url     : https://prove2.me/submissions/5da5ed05-6ec9-4e74-8854-68d0417dc65c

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

namespace HlawkaBroadInteriorFirstChart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(2299163/4194304:ℚ), (-22295/1048576:ℚ), (37877/262144:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(3/8:ℚ), (5/24:ℚ), (5/24:ℚ), (5/24:ℚ)] ![(69299017/200000000:ℚ), (325540779/1000000000:ℚ), (40995517/125000000:ℚ)],
  cornerProfileOf 2 ![(3/8:ℚ), (101/400:ℚ), (101/400:ℚ), (3/25:ℚ)] ![(322416111/1000000000:ℚ), (159359169/500000000:ℚ), (358865551/1000000000:ℚ)],
  cornerProfileOf 2 ![(3/8:ℚ), (3/8:ℚ), (1/8:ℚ), (1/8:ℚ)] ![(7322253/31250000:ℚ), (95710201/250000000:ℚ), (3828471/10000000:ℚ)],
  cornerProfileOf 2 ![(3/8:ℚ), (3/8:ℚ), (13/100:ℚ), (3/25:ℚ)] ![(234503743/1000000000:ℚ), (95571767/250000000:ℚ), (383209189/1000000000:ℚ)],
  cornerProfileOf 2 ![(19/50:ℚ), (19/50:ℚ), (3/25:ℚ), (3/25:ℚ)] ![(113655043/500000000:ℚ), (192990039/500000000:ℚ), (96677459/250000000:ℚ)],
  cornerProfileOf 2 ![(23/50:ℚ), (9/50:ℚ), (9/50:ℚ), (9/50:ℚ)] ![(41203703/125000000:ℚ), (334580091/1000000000:ℚ), (67158057/200000000:ℚ)],
  cornerProfileOf 2 ![(23/50:ℚ), (21/100:ℚ), (21/100:ℚ), (3/25:ℚ)] ![(151745649/500000000:ℚ), (314915891/1000000000:ℚ), (381592811/1000000000:ℚ)],
  cornerProfileOf 2 ![(23/50:ℚ), (3/10:ℚ), (3/25:ℚ), (3/25:ℚ)] ![(113655043/500000000:ℚ), (193442033/500000000:ℚ), (48225731/125000000:ℚ)]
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

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (2590353/8388608:ℚ) (1552903909443,1552903909466) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (14186863/8388608:ℚ) (22997617953249,22997617953381) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (448611/8388608:ℚ) (96430189664,96430189670) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4642915/8388608:ℚ) (3915835626124,3915835626151) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (12134301/8388608:ℚ) (17951837010024,17951837010097) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (3285565/16777216:ℚ) (754522976240,754522976256) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (11674173/16777216:ℚ) (5628313485261,5628313485286) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (21880259/16777216:ℚ) (15233432999769,15233432999815) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (997919/16777216:ℚ) (114138184947,114138184954) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (7390689/16777216:ℚ) (2727080300462,2727080300489) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (17775135/16777216:ℚ) (10959014028827,10959014028837) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_leaf box_0000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half true true

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (1693131/8388608:ℚ) (791502169989,791502170006) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (6695477/8388608:ℚ) (6995502123272,6995502123292) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (10081739/8388608:ℚ) (13382960688906,13382960688935) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (5281403/16777216:ℚ) (1601015149213,1601015149235) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (11495813/16777216:ℚ) (5492632359482,5492632359507) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (3107205/16777216:ℚ) (690641594004,690641594019) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (13670011/16777216:ℚ) (7227963487670,7227963487689) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw23 := cornerPower qLo qHi (173803/2097152:ℚ) (193084727284,193084727292) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (2270955/2097152:ℚ) (11345034356870,11345034356883) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1923349/2097152:ℚ) (8718666896187,8718666896198) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (723265/4194304:ℚ) (616735764644,616735764659) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (1373887/4194304:ℚ) (1705118572652,1705118572675) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (3471039/4194304:ℚ) (7408246604264,7408246604282) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (2820417/4194304:ℚ) (5331349232950,5331349232975) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw26,pw27,pw28,pw29]⟩

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw30 := cornerPower qLo qHi (3890979/33554432:ℚ) (328825012468,328825012479) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (12886237/33554432:ℚ) (2194077172014,2194077172040) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (21274845/33554432:ℚ) (4856932789327,4856932789353) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (29056803/33554432:ℚ) (7960430857225,7960430857240) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (12457947/33554432:ℚ) (2079625944997,2079625945022) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (21096485/33554432:ℚ) (4792553721592,4792553721619) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (12707877/33554432:ℚ) (2146139478624,2146139478649) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (20846555/33554432:ℚ) (4702876048760,4702876048787) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt5 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw40 := cornerPower qLo qHi (8174463/33554432:ℚ) (1066491266028,1066491266047) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (16991361/33554432:ℚ) (3401019707002,3401019707030) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (24951679/33554432:ℚ) (6253085816402,6253085816425) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw40,pw41,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (2517401/8388608:ℚ) (1484159802902,1484159802924) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (3774055/8388608:ℚ) (2819717192927,2819717192954) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (5871207/8388608:ℚ) (5680548028851,5680548028875) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (4614553/8388608:ℚ) (3877990298291,3877990298319) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw43,pw44,pw45,pw46]⟩

private def gap3Cap : ℚ := pw38.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt10 pt7 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw47 := cornerPower qLo qHi (18244067/67108864:ℚ) (1268974570459,1268974570480) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (32087581/67108864:ℚ) (3105346061122,3105346061150) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (40476189/67108864:ℚ) (4487180118764,4487180118791) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (43409891/67108864:ℚ) (5013477328436,5013477328462) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (26811035/67108864:ℚ) (2335854808713,2335854808739) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (40297829/67108864:ℚ) (4455881158728,4455881158755) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (31909221/67108864:ℚ) (3078032250061,3078032250089) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (35199643/67108864:ℚ) (3596064955594,3596064955622) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt9 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw57 := cornerPower qLo qHi (22527551/67108864:ℚ) (1772651312594,1772651312618) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (36192705/67108864:ℚ) (3758186148730,3758186148758) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (39304767/67108864:ℚ) (4283100593809,4283100593837) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw57,pw58,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (6105673/16777216:ℚ) (2014758930105,2014758930129) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (8574391/16777216:ℚ) (3451096486053,3451096486081) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (10671543/16777216:ℚ) (4881648160057,4881648160084) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (8202825/16777216:ℚ) (3217086072857,3217086072884) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw60,pw61,pw62,pw63]⟩

private def gap5Cap : ℚ := pw55.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw64 := cornerPower qLo qHi (46950243/134217728:ℚ) (1892275755314,1892275755338) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (70490269/134217728:ℚ) (3603433854864,3603433854892) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (78878877/134217728:ℚ) (4306383786773,4306383786801) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (72116067/134217728:ℚ) (3736046089155,3736046089183) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (55517211/134217728:ℚ) (2468047547847,2468047547874) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (78700517/134217728:ℚ) (4290960353458,4290960353486) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (70311909/134217728:ℚ) (3588993355671,3588993355699) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (63905819/134217728:ℚ) (3084714411059,3084714411086) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw73.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt13 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw74 := cornerPower qLo qHi (51233727/134217728:ℚ) (2173117455198,2173117455223) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (74595393/134217728:ℚ) (3941662463613,3941662463640) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (68010943/134217728:ℚ) (3404629039166,3404629039194) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw74,pw75,pw75,pw76]⟩

private def pw77 := cornerPower qLo qHi (13282217/33554432:ℚ) (2301894260272,2301894260298) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (18175063/33554432:ℚ) (3784127387422,3784127387449) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (20272215/33554432:ℚ) (4499176556762,4499176556789) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (15379369/33554432:ℚ) (2904000432477,2904000432504) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw55,![pw77,pw78,pw79,pw80]⟩

private def gap7Cap : ℚ := pw72.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt18 pt15 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def pw81 := cornerPower qLo qHi (224267/524288:ℚ) (2602906857596,2602906857623) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (300021/524288:ℚ) (4128346517039,4128346517066) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw81,pw82,pw82,pw81]⟩

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_leaf box_0011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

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

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw83 := cornerPower qLo qHi (504717/16777216:ℚ) (38744226979,38744226984) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (24661107/16777216:ℚ) (18414189625394,18414189625473) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (8893325/16777216:ℚ) (3656756155334,3656756155361) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw83,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (4788201/16777216:ℚ) (1370605897877,1370605897899) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (3600407/16777216:ℚ) (872290836397,872290836414) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (20377623/16777216:ℚ) (13608934789856,13608934789887) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw86,pw87,pw88,pw86]⟩

private def gap8Cap : ℚ := pw13.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt7 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw89 := cornerPower qLo qHi (7681261/33554432:ℚ) (966320028094,966320028112) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (9095955/33554432:ℚ) (1263229446277,1263229446298) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (34261779/33554432:ℚ) (10336173448503,10336173448508) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (16069869/33554432:ℚ) (3113350133316,3113350133344) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (11964745/33554432:ℚ) (1950653715916,1950653715941) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (13201079/33554432:ℚ) (2279646782472,2279646782497) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (29978295/33554432:ℚ) (8364254516254,8364254516267) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw93,pw94,pw95,pw93]⟩

private def gap9Cap : ℚ := pw38.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_leaf box_010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt11 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw96 := cornerPower qLo qHi (22034349/67108864:ℚ) (1711535341076,1711535341100) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (28297299/67108864:ℚ) (2544390359856,2544390359882) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (53463123/67108864:ℚ) (6974670326003,6974670326023) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (30422957/67108864:ℚ) (2853914901054,2853914901081) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (26317833/67108864:ℚ) (2268117629204,2268117629229) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (32402423/67108864:ℚ) (3153777520903,3153777520931) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (49179639/67108864:ℚ) (6109964673371,6109964673394) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw100,pw101,pw102,pw100]⟩

private def gap10Cap : ℚ := pw55.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_leaf box_01010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt15 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw103 := cornerPower qLo qHi (50740525/134217728:ℚ) (2140054252509,2140054252534) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (66699987/134217728:ℚ) (3301201517625,3301201517653) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (91865811/134217728:ℚ) (5483103739518,5483103739543) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (59129133/134217728:ℚ) (2727345015313,2727345015340) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (55024009/134217728:ℚ) (2433386762710,2433386762736) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (70805111/134217728:ℚ) (3628976487900,3628976487928) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (87582327/134217728:ℚ) (5083448268395,5083448268421) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw107,pw108,pw109,pw107]⟩

private def gap11Cap : ℚ := pw72.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010100 : CornerCheck form profiles criticalQ box_0101010100 :=
  cornerCheck_leaf box_0101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt19 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def pw110 := cornerPower qLo qHi (59307493/134217728:ℚ) (2740395836961,2740395836987) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (74910235/134217728:ℚ) (3968063109851,3968063109878) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (83298843/134217728:ℚ) (4695067825467,4695067825494) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (50918885/134217728:ℚ) (2151989525022,2151989525047) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw110,pw111,pw112,pw113]⟩

private theorem check_0101010101 : CornerCheck form profiles criticalQ box_0101010101 :=
  cornerCheck_leaf box_0101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt20 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_010101010 : CornerCheck form profiles criticalQ box_010101010 :=
  cornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def pw114 := cornerPower qLo qHi (28459575/67108864:ℚ) (2567555732659,2567555732685) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (34454985/67108864:ℚ) (3476236050109,3476236050136) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (47037897/67108864:ℚ) (5693634474407,5693634474431) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (24265271/67108864:ℚ) (1994214648515,1994214648540) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw114,pw115,pw116,pw117]⟩

private def gap12Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw73.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010110 : CornerCheck form profiles criticalQ box_0101010110 :=
  cornerCheck_leaf box_0101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt28 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def pw118 := cornerPower qLo qHi (30601317/67108864:ℚ) (2880479270163,2880479270190) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (36507547/67108864:ℚ) (3810134426229,3810134426257) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (44896155/67108864:ℚ) (5288249362029,5288249362055) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (22212709/67108864:ℚ) (1733545741652,1733545741676) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw118,pw119,pw120,pw121]⟩

private theorem check_0101010111 : CornerCheck form profiles criticalQ box_0101010111 :=
  cornerCheck_leaf box_0101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_010101011 : CornerCheck form profiles criticalQ box_010101011 :=
  cornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : CornerCheck form profiles criticalQ box_01010101 :=
  cornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : CornerCheck form profiles criticalQ box_0101010 :=
  cornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private def pw122 := cornerPower qLo qHi (14106487/33554432:ℚ) (2532383339319,2532383339346) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (15253641/33554432:ℚ) (2866462676445,2866462676473) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (27836553/33554432:ℚ) (7437122952246,7437122952264) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (9912183/33554432:ℚ) (1447553551976,1447553551997) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw122,pw123,pw124,pw125]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010110 : CornerCheck form profiles criticalQ box_01010110 :=
  cornerCheck_leaf box_01010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt26 pt24 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010111 : RayRectangle := box_0101011.half true true

private def pw126 := cornerPower qLo qHi (16248229/33554432:ℚ) (3168296310633,3168296310661) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (17306203/33554432:ℚ) (3501442892915,3501442892943) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (25694811/33554432:ℚ) (6550821576775,6550821576797) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (7859621/33554432:ℚ) (1002124320978,1002124320997) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw126,pw127,pw128,pw129]⟩

private theorem check_01010111 : CornerCheck form profiles criticalQ box_01010111 :=
  cornerCheck_leaf box_01010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0101011 : CornerCheck form profiles criticalQ box_0101011 :=
  cornerCheck_split box_0101011 true check_01010110 check_01010111

private theorem check_010101 : CornerCheck form profiles criticalQ box_010101 :=
  cornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : CornerCheck form profiles criticalQ box_01010 :=
  cornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw130 := cornerPower qLo qHi (6929943/16777216:ℚ) (2462577342481,2462577342508) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (5652969/16777216:ℚ) (1783179646314,1783179646338) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (18235881/16777216:ℚ) (11412650171732,11412650171745) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2735639/16777216:ℚ) (564399575325,564399575339) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw130,pw131,pw132,pw133]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010110 : CornerCheck form profiles criticalQ box_010110 :=
  cornerCheck_leaf box_010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt24 pt22 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half true false

private def pw134 := cornerPower qLo qHi (4000407/8388608:ℚ) (3092421544578,3092421544605) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (3339625/8388608:ℚ) (2322883170447,2322883170473) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (8582505/8388608:ℚ) (10368822239825,10368822239831) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (854679/8388608:ℚ) (267852997425,267852997434) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw134,pw135,pw136,pw137]⟩

private theorem check_0101110 : CornerCheck form profiles criticalQ box_0101110 :=
  cornerCheck_leaf box_0101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt32 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0101111 : RayRectangle := box_010111.half true true

private def pw138 := cornerPower qLo qHi (9071685/16777216:ℚ) (3773674156195,3773674156222) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (7705531/16777216:ℚ) (2913491216941,2913491216968) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (16094139/16777216:ℚ) (9362417898049,9362417898056) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (683077/16777216:ℚ) (62590080941,62590080947) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw138,pw139,pw140,pw141]⟩

private theorem check_0101111 : CornerCheck form profiles criticalQ box_0101111 :=
  cornerCheck_leaf box_0101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt33 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_010111 : CornerCheck form profiles criticalQ box_010111 :=
  cornerCheck_split box_010111 true check_0101110 check_0101111

private theorem check_01011 : CornerCheck form profiles criticalQ box_01011 :=
  cornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def pw142 := cornerPower qLo qHi (1199929/8388608:ℚ) (458611270574,458611270586) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (15577287/8388608:ℚ) (26671102308297,26671102308476) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw142,pw142,pw143,pw142]⟩

private def pw144 := cornerPower qLo qHi (3341671/8388608:ℚ) (2325139134064,2325139134090) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (852633/8388608:ℚ) (266837418188,266837418198) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (13435545/8388608:ℚ) (21097377228312,21097377228421) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw144,pw145,pw146,pw145]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_leaf box_0110 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt22 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw147 := cornerPower qLo qHi (2206271/4194304:ℚ) (3612383093928,3612383093956) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (939457/4194304:ℚ) (933508581766,933508581783) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (6182337/4194304:ℚ) (18495016471488,18495016471567) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw147,pw148,pw149,pw148]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt34 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def box_011110 : RayRectangle := box_01111.half false false

private def box_0111100 : RayRectangle := box_011110.half true false

private def pw150 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (15755027/33554432:ℚ) (3017227723597,3017227723625) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (9410797/33554432:ℚ) (1333229696298,1333229696319) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (42965229/33554432:ℚ) (14796978679983,14796978680025) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (1022189/33554432:ℚ) (39523030347,39523030352) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw150,pw13,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (17896769/33554432:ℚ) (3692703608186,3692703608214) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (11463359/33554432:ℚ) (1822691902130,1822691902153) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (40823487/33554432:ℚ) (13645068917581,13645068917612) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (3074751/33554432:ℚ) (226414437648,226414437657) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw150,pw38,![pw155,pw156,pw157,pw158]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111100 : CornerCheck form profiles criticalQ box_0111100 :=
  cornerCheck_leaf box_0111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt35 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0111101 : RayRectangle := box_011110.half true true

private def pw159 := cornerPower qLo qHi (20038511/33554432:ℚ) (4417245645667,4417245645694) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (13515921/33554432:ℚ) (2366418638361,2366418638387) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (38681745/33554432:ℚ) (12527984498370,12527984498392) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (5127313/33554432:ℚ) (509204691786,509204691799) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw150,pw15,![pw159,pw160,pw161,pw162]⟩

private theorem check_0111101 : CornerCheck form profiles criticalQ box_0111101 :=
  cornerCheck_leaf box_0111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt36 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_split box_011110 true check_0111100 check_0111101

private def box_011111 : RayRectangle := box_01111.half false true

private def pw163 := cornerPower qLo qHi (5483413/8388608:ℚ) (5097464374871,5097464374897) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (2905195/8388608:ℚ) (1862522846038,1862522846062) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (11293803/8388608:ℚ) (16021323683188,16021323683242) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw163,pw164,pw165,pw164]⟩

private def pw166 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap17Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw166.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw166 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_leaf box_011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt42 pt39 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_split box_01111 false check_011110 check_011111

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 false check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half true false

private def pw167 := cornerPower qLo qHi (1382001/4194304:ℚ) (1721107027297,1721107027320) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (3860879/4194304:ℚ) (8769665187676,8769665187686) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (4527729/4194304:ℚ) (11288942968632,11288942968645) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw167,pw168,pw167,pw169]⟩

private def pw170 := cornerPower qLo qHi (7423145/16777216:ℚ) (2746086010837,2746086010864) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (13548375/16777216:ℚ) (7126292958975,7126292958994) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (965463/16777216:ℚ) (108310720409,108310720415) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (11617449/16777216:ℚ) (5585030227334,5585030227359) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw170,pw171,pw172,pw173]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt44 pt5 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw174 := cornerPower qLo qHi (3834873/8388608:ℚ) (2892075112808,2892075112835) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (8748039/8388608:ℚ) (10687578090022,10687578090030) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (8029177/8388608:ℚ) (9329444957809,9329444957817) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw174,pw175,pw174,pw176]⟩

private def pw177 := cornerPower qLo qHi (9564887/16777216:ℚ) (4103984089394,4103984089421) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (15600937/16777216:ℚ) (8911770246014,8911770246024) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (1176279/16777216:ℚ) (148122536921,148122536928) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw177,pw178,pw179,pw177]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt46 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def pw180 := cornerPower qLo qHi (5976615/8388608:ℚ) (5843037166711,5843037166735) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (10800601/8388608:ℚ) (14926649992385,14926649992428) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw180,pw181,pw180,pw180]⟩

private def pw182 := cornerPower qLo qHi (13848371/16777216:ℚ) (7378006148674,7378006148692) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (19706061/16777216:ℚ) (12904971912697,12904971912722) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (5459763/16777216:ℚ) (1687554107563,1687554107586) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw182,pw183,pw184,pw184]⟩

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_leaf box_1001 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw185 := cornerPower qLo qHi (16741431/33554432:ℚ) (3322071534537,3322071534565) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (25201609/33554432:ℚ) (6352649445107,6352649445129) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (8424393/33554432:ℚ) (1118633032919,1118633032938) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw185,pw186,pw187,pw185]⟩

private theorem check_101000 : CornerCheck form profiles criticalQ box_101000 :=
  cornerCheck_leaf box_101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt45 pt9 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_101001 : RayRectangle := box_10100.half true true

private def pw188 := cornerPower qLo qHi (21024915/33554432:ℚ) (4766809749608,4766809749634) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (29306733/33554432:ℚ) (8069227636833,8069227636848) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (4140909/33554432:ℚ) (362925228535,362925228546) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (12636307/33554432:ℚ) (2127013731272,2127013731297) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw188,pw189,pw190,pw191]⟩

private theorem check_101001 : CornerCheck form profiles criticalQ box_101001 :=
  cornerCheck_leaf box_101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt47 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def pw192 := cornerPower qLo qHi (35378003/67108864:ℚ) (3624988295124,3624988295151) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (48508077/67108864:ℚ) (5978255157354,5978255157377) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (23342253/67108864:ℚ) (1875328573341,1875328573365) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (26989395/67108864:ℚ) (2360531796336,2360531796362) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw192,pw193,pw194,pw195]⟩

private theorem check_1010100 : CornerCheck form profiles criticalQ box_1010100 :=
  cornerCheck_leaf box_1010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt50 pt13 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half false false

private def pw196 := cornerPower qLo qHi (31094519/67108864:ℚ) (2954406828229,2954406828256) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (44402953/67108864:ℚ) (5196469623230,5196469623256) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (27625737/67108864:ℚ) (2449349853036,2449349853062) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw196,pw197,pw198,pw196]⟩

private def pw199 := cornerPower qLo qHi (64084179/134217728:ℚ) (3098371094737,3098371094764) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (86910765/134217728:ℚ) (5021807092166,5021807092193) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (61744941/134217728:ℚ) (2921037738476,2921037738503) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (55695571/134217728:ℚ) (2480626661785,2480626661811) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw199,pw200,pw201,pw202]⟩

private theorem check_101010100 : CornerCheck form profiles criticalQ box_101010100 :=
  cornerCheck_leaf box_101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt53 pt17 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def box_10101010100 : RayRectangle := box_1010101010.half false false

private def pw203 := cornerPower qLo qHi (59800695/134217728:ℚ) (2776603574386,2776603574413) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (82805641/134217728:ℚ) (4651083963022,4651083963049) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (66028425/134217728:ℚ) (3248676187064,3248676187092) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw203,pw204,pw205,pw203]⟩

private def pw206 := cornerPower qLo qHi (112929563/268435456:ℚ) (2535146228795,2535146228821) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (155505893/268435456:ℚ) (4209363616836,4209363616863) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (147117285/268435456:ℚ) (3855187927460,3855187927488) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (121318171/268435456:ℚ) (2840038355984,2840038356011) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw72,pw15,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (121496531/268435456:ℚ) (2846659018879,2846659018906) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (163716141/268435456:ℚ) (4567009043577,4567009043604) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (138550317/268435456:ℚ) (3505479959404,3505479959432) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (113107923/268435456:ℚ) (2541495331484,2541495331511) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw72,pw55,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw215 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap18Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw215.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw215 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101010100 : CornerCheck form profiles criticalQ box_10101010100 :=
  cornerCheck_leaf box_10101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def pw216 := cornerPower qLo qHi (15423959/33554432:ℚ) (2917356622909,2917356622937) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (20227625/33554432:ℚ) (4483501514284,4483501514312) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (18130473/33554432:ℚ) (3769423423253,3769423423281) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (13326807/33554432:ℚ) (2314154452716,2314154452742) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw15,pw55,![pw216,pw217,pw218,pw219]⟩

private def gap19Cap : ℚ := pw214.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_uniform pw214 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101010101 : CornerCheck form profiles criticalQ box_10101010101 :=
  cornerCheck_leaf box_10101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt57 pt20 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_1010101010 : CornerCheck form profiles criticalQ box_1010101010 :=
  cornerCheck_split box_1010101010 false check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half true true

private def pw220 := cornerPower qLo qHi (8247415/16777216:ℚ) (3244847713015,3244847713043) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (10626953/16777216:ℚ) (4849358435922,4849358435948) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (8529801/16777216:ℚ) (3422694498332,3422694498360) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (6150263/16777216:ℚ) (2038129631388,2038129631413) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw220,pw221,pw222,pw223]⟩

private theorem check_1010101011 : CornerCheck form profiles criticalQ box_1010101011 :=
  cornerCheck_leaf box_1010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt54 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_101010101 : CornerCheck form profiles criticalQ box_101010101 :=
  cornerCheck_split box_101010101 true check_1010101010 check_1010101011

private theorem check_10101010 : CornerCheck form profiles criticalQ box_10101010 :=
  cornerCheck_split box_10101010 false check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def pw224 := cornerPower qLo qHi (72651147/134217728:ℚ) (3780077073124,3780077073152) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (95121013/134217728:ℚ) (5794222158859,5794222158883) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (53177973/134217728:ℚ) (2305267264503,2305267264529) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (47485323/134217728:ℚ) (1926570475690,1926570475715) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw224,pw225,pw226,pw227]⟩

private theorem check_101010110 : CornerCheck form profiles criticalQ box_101010110 :=
  cornerCheck_leaf box_101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt52 pt54 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_101010111 : RayRectangle := box_10101011.half false true

private def pw228 := cornerPower qLo qHi (4659143/8388608:ℚ) (3937550696589,3937550696617) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (5826617/8388608:ℚ) (5612321619511,5612321619536) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (3729465/8388608:ℚ) (2767097542423,2767097542450) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (2561991/8388608:ℚ) (1526041415116,1526041415139) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw228,pw229,pw230,pw231]⟩

private theorem check_101010111 : CornerCheck form profiles criticalQ box_101010111 :=
  cornerCheck_leaf box_101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt60 pt59 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_10101011 : CornerCheck form profiles criticalQ box_10101011 :=
  cornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : CornerCheck form profiles criticalQ box_1010101 :=
  cornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : CornerCheck form profiles criticalQ box_101010 :=
  cornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half false false

private def pw232 := cornerPower qLo qHi (43944971/67108864:ℚ) (5111776151767,5111776151794) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (56718325/67108864:ℚ) (7659637244580,7659637244597) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (14775285/67108864:ℚ) (908432940350,908432940368) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (18779147/67108864:ℚ) (1328467273808,1328467273829) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw232,pw233,pw234,pw235]⟩

private theorem check_1010110 : CornerCheck form profiles criticalQ box_1010110 :=
  cornerCheck_leaf box_1010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt51 pt52 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1010111 : RayRectangle := box_101011.half false true

private def box_10101110 : RayRectangle := box_1010111.half true false

private def pw236 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (39661487/67108864:ℚ) (4344875111165,4344875111193) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (52613201/67108864:ℚ) (6799750556079,6799750556099) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (19058769/67108864:ℚ) (1359955539266,1359955539288) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (22884271/67108864:ℚ) (1817346233047,1817346233071) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw38,pw236,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (10389157/16777216:ℚ) (4678499208357,4678499208384) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (12679515/16777216:ℚ) (6415658115857,6415658115879) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (6388059/16777216:ℚ) (2164434393165,2164434393190) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (4097701/16777216:ℚ) (1070824360256,1070824360275) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw15,pw236,![pw241,pw242,pw243,pw244]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw39.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101110 : CornerCheck form profiles criticalQ box_10101110 :=
  cornerCheck_leaf box_10101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt63 pt61 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10101111 : RayRectangle := box_1010111.half true true

private def pw245 := cornerPower qLo qHi (2865007/4194304:ℚ) (5465557569498,5465557569523) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (3426449/4194304:ℚ) (7257975793900,7257975793919) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (1329297/4194304:ℚ) (1618242764167,1618242764190) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (767855/4194304:ℚ) (678077385858,678077385873) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw249.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw249 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101111 : CornerCheck form profiles criticalQ box_10101111 :=
  cornerCheck_leaf box_10101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt62 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1010111 : CornerCheck form profiles criticalQ box_1010111 :=
  cornerCheck_split box_1010111 true check_10101110 check_10101111

private theorem check_101011 : CornerCheck form profiles criticalQ box_101011 :=
  cornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw250 := cornerPower qLo qHi (29591883/33554432:ℚ) (8194020409120,8194020409134) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (37516981/33554432:ℚ) (11935367587206,11935367587223) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (4426059/33554432:ℚ) (403326419816,403326419827) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw250,pw251,pw252,pw252]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt49 pt51 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw253 := cornerPower qLo qHi (25308399/33554432:ℚ) (6395367729447,6395367729470) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (33411857/33554432:ℚ) (9932737640592,9932737640596) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (142575/33554432:ℚ) (1741542657,1741542660) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (8531183/33554432:ℚ) (1141191157998,1141191158017) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw13,pw150,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (52511939/67108864:ℚ) (6779019609166,6779019609186) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (64928573/67108864:ℚ) (9489979004359,9489979004365) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (6208317/67108864:ℚ) (229856215542,229856215551) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (10568899/67108864:ℚ) (534159714706,534159714720) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw38,pw150,![pw257,pw258,pw259,pw260]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt67 pt62 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half true false

private def box_101110100 : RayRectangle := box_10111010.half false false

private def pw261 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (48228455/67108864:ℚ) (5923727442539,5923727442563) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (60823449/67108864:ℚ) (8556735030319,8556735030331) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (10491801/67108864:ℚ) (527996959028,527996959041) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (14674023/67108864:ℚ) (898584890282,898584890299) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw38,pw261,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (89785083/134217728:ℚ) (5287574772488,5287574772514) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (111541509/134217728:ℚ) (7457808487373,7457808487390) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (36044037/134217728:ℚ) (1244582609439,1244582609460) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (31064827/134217728:ℚ) (983312221012,983312221031) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower qLo qHi (98352051/134217728:ℚ) (6109253146870,6109253146894) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (119751757/134217728:ℚ) (8346415386453,8346415386466) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (27477069/134217728:ℚ) (809497025751,809497025768) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (22854579/134217728:ℚ) (604536780771,604536780786) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw55,pw261,![pw270,pw271,pw272,pw273]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110100 : CornerCheck form profiles criticalQ box_101110100 :=
  cornerCheck_leaf box_101110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_101110101 : RayRectangle := box_10111010.half false true

private def pw274 := cornerPower qLo qHi (12530899/16777216:ℚ) (6296881947914,6296881947936) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (14732077/16777216:ℚ) (8138033822155,8138033822169) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (4246317/16777216:ℚ) (1133028970958,1133028970977) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (2045139/16777216:ℚ) (355917158653,355917158664) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw15,pw261,![pw274,pw275,pw276,pw277]⟩

private theorem check_101110101 : CornerCheck form profiles criticalQ box_101110101 :=
  cornerCheck_leaf box_101110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt71 pt65 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_split box_10111010 false check_101110100 check_101110101

private def box_10111011 : RayRectangle := box_1011101.half true true

private def box_101110110 : RayRectangle := box_10111011.half false false

private def pw278 := cornerPower qLo qHi (106919019/134217728:ℚ) (6973923175960,6973923175980) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (127962005/134217728:ℚ) (9271405059089,9271405059097) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (18910101/134217728:ℚ) (447726707680,447726707692) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (14644331/134217728:ℚ) (298568255422,298568255432) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw55,pw150,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw282.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw282 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110110 : CornerCheck form profiles criticalQ box_101110110 :=
  cornerCheck_leaf box_101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt68 pt71 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_101110111 : RayRectangle := box_10111011.half false true

private def pw283 := cornerPower qLo qHi (6800885/8388608:ℚ) (7170858182659,7170858182678) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (7879179/8388608:ℚ) (9054716577702,9054716577711) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (1587723/8388608:ℚ) (714836259380,714836259396) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (509429/8388608:ℚ) (117957276780,117957276786) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw15,pw150,![pw283,pw284,pw285,pw286]⟩

private theorem check_101110111 : CornerCheck form profiles criticalQ box_101110111 :=
  cornerCheck_leaf box_101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt73 pt72 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_split box_10111011 false check_101110110 check_101110111

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 true check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw287 := cornerPower qLo qHi (61078907/67108864:ℚ) (8613765690475,8613765690486) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (73138821/67108864:ℚ) (11461118066575,11461118066589) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (2358651/67108864:ℚ) (49577011900,49577011904) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw287,pw288,pw289,pw289]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt66 pt68 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half true false

private def pw290 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (56795423/67108864:ℚ) (7676146196641,7676146196658) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (69033697/67108864:ℚ) (10458401546930,10458401546936) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (1924833/67108864:ℚ) (35923174708,35923174712) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (6463775/67108864:ℚ) (245026278715,245026278724) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw38,pw290,![pw291,pw292,pw293,pw294]⟩

private def pw295 := cornerPower qLo qHi (14672641/16777216:ℚ) (8086056845158,8086056845173) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (16784639/16777216:ℚ) (10007013499166,10007013499169) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (2104575/16777216:ℚ) (372450325337,372450325348) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (7423/16777216:ℚ) (48285104,48285107) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw15,pw290,![pw295,pw296,pw297,pw298]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw166.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw166 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111110 : CornerCheck form profiles criticalQ box_10111110 :=
  cornerCheck_leaf box_10111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt76 pt74 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_10111111 : RayRectangle := box_1011111.half true true

private def pw299 := cornerPower qLo qHi (1967939/2097152:ℚ) (9041199816376,9041199816385) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (2226365/2097152:ℚ) (10994003241100,10994003241110) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (129213/2097152:ℚ) (120693066894,120693066900) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw299,pw300,pw301,pw301]⟩

private def pw302 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw302.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw302 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111111 : CornerCheck form profiles criticalQ box_10111111 :=
  cornerCheck_leaf box_10111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt75 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_split box_1011111 true check_10111110 check_10111111

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_split box_101111 false check_1011110 check_1011111

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def pw303 := cornerPower qLo qHi (116719845/268435456:ℚ) (2671324877500,2671324877526) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (151715611/268435456:ℚ) (4047912011527,4047912011555) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (160104219/268435456:ℚ) (4408345344481,4408345344508) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (108331237/268435456:ℚ) (2373494274593,2373494274619) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw72,pw15,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower qLo qHi (125286813/268435456:ℚ) (2988692274291,2988692274318) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (159925859/268435456:ℚ) (4400564123726,4400564123754) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (151537251/268435456:ℚ) (4040372071913,4040372071941) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (100120989/268435456:ℚ) (2094774055931,2094774055956) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw72,pw55,![pw307,pw308,pw309,pw310]⟩

private def gap26Cap : ℚ := pw214.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_uniform pw214 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_leaf box_11000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt58 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def pw311 := cornerPower qLo qHi (63590977/134217728:ℚ) (3060661949256,3060661949284) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (79015359/134217728:ℚ) (4318199666418,4318199666445) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (46813761/134217728:ℚ) (1883564687495,1883564687519) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw311,pw312,pw312,pw313]⟩

private def gap27Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw215.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw215 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_leaf box_11000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt80 pt29 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def pw314 := cornerPower qLo qHi (67874461/134217728:ℚ) (3393806471222,3393806471249) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (83120483/134217728:ℚ) (4679144007357,4679144007384) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (74731875/134217728:ℚ) (3953098988489,3953098988517) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (42708637/134217728:ℚ) (1628573585942,1628573585964) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw314,pw315,pw316,pw317]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def pw318 := cornerPower qLo qHi (32743059/67108864:ℚ) (3206487697964,3206487697992) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (38560109/67108864:ℚ) (4155200967289,4155200967316) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (42754413/67108864:ℚ) (4894023200130,4894023200157) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (20160147/67108864:ℚ) (1486606302983,1486606303005) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw318,pw319,pw320,pw321]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt81 pt31 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pw322 := cornerPower qLo qHi (34884801/67108864:ℚ) (3545218361508,3545218361536) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (40612671/67108864:ℚ) (4511184811794,4511184811821) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (18107585/67108864:ℚ) (1253961367531,1253961367552) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw322,pw323,pw323,pw324]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt82 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def pw325 := cornerPower qLo qHi (76441429/134217728:ℚ) (4097383808877,4097383808905) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (91330731/134217728:ℚ) (5432571426924,5432571426950) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (66164907/134217728:ℚ) (3259325761690,3259325761717) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (34498389/134217728:ℚ) (1161059783194,1161059783214) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw325,pw326,pw327,pw328]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt61 pt82 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw329 := cornerPower qLo qHi (39168285/67108864:ℚ) (4259551949696,4259551949724) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (44717795/67108864:ℚ) (5254989990884,5254989990910) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (36329187/67108864:ℚ) (3780673075322,3780673075350) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (14002461/67108864:ℚ) (834282874799,834282874816) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw329,pw330,pw331,pw332]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt85 pt84 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def box_110000100 : RayRectangle := box_11000010.half true false

private def pw333 := cornerPower qLo qHi (4329775/8388608:ℚ) (3505579531570,3505579531597) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (4583121/8388608:ℚ) (3836207147244,3836207147272) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (6155985/8388608:ℚ) (6123407602914,6123407602937) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (1708335/8388608:ℚ) (802796907425,802796907442) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw13,pw55,![pw333,pw334,pw335,pw336]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt83 pt33 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half true true

private def pw337 := cornerPower qLo qHi (18389971/33554432:ℚ) (3855291056199,3855291056227) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (19358765/33554432:ℚ) (4182119625405,4182119625432) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (23553069/33554432:ℚ) (5706732030411,5706732030436) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (5807059/33554432:ℚ) (620276926914,620276926929) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw337,pw338,pw339,pw340]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt84 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw341 := cornerPower qLo qHi (20531713/33554432:ℚ) (4590799645186,4590799645213) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (21411327/33554432:ℚ) (4906409799781,4906409799807) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (3754497/33554432:ℚ) (310732467152,310732467163) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw341,pw342,pw342,pw343]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt86 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def pw344 := cornerPower qLo qHi (43451769/67108864:ℚ) (5021145252280,5021145252307) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (48822919/67108864:ℚ) (6039871365418,6039871365442) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (32045703/67108864:ℚ) (3098924921550,3098924921578) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (9897337/67108864:ℚ) (481372912075,481372912087) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw38,pw236,![pw344,pw345,pw346,pw347]⟩

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_leaf box_11000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt64 pt86 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11000101 : RayRectangle := box_1100010.half true true

private def pw348 := cornerPower qLo qHi (47735253/67108864:ℚ) (5828000815114,5828000815138) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (52928043/67108864:ℚ) (6864355943555,6864355943575) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (27762219/67108864:ℚ) (2468556784275,2468556784301) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (5792213/67108864:ℚ) (205921809593,205921809602) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw348,pw349,pw350,pw351]⟩

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_leaf box_11000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt65 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw352 := cornerPower qLo qHi (24815197/33554432:ℚ) (6198961415433,6198961415456) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (25516451/33554432:ℚ) (6478896004813,6478896004835) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (17127843/33554432:ℚ) (3444420066830,3444420066858) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (350627/33554432:ℚ) (7250043181,7250043185) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw352,pw353,pw354,pw355]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt91 pt89 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def box_110010000 : RayRectangle := box_11001000.half true false

private def pw356 := cornerPower qLo qHi (34391599/67108864:ℚ) (3466105437038,3466105437066) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (32717265/67108864:ℚ) (3202485045099,3202485045127) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (57883089/67108864:ℚ) (7910441647232,7910441647247) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (9225775/67108864:ℚ) (430641347569,430641347581) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw236,pw15,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (36533341/67108864:ℚ) (3814402039540,3814402039568) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (34769827/67108864:ℚ) (3526716887306,3526716887334) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (55741347/67108864:ℚ) (7451576668592,7451576668610) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (7173213/67108864:ℚ) (288999139790,288999139800) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw236,pw55,![pw360,pw361,pw362,pw363]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt87 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half true true

private def pw364 := cornerPower qLo qHi (38675083/67108864:ℚ) (4174854961971,4174854961999) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (36822389/67108864:ℚ) (3862345433275,3862345433302) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (53599605/67108864:ℚ) (7002911826150,7002911826170) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (5120651/67108864:ℚ) (169385483643,169385483650) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw236,pw38,![pw364,pw365,pw366,pw367]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt88 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 true check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw368 := cornerPower qLo qHi (2535639/4194304:ℚ) (4503714095233,4503714095260) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (2182953/4194304:ℚ) (3552057906928,3552057906956) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (3755817/4194304:ℚ) (8394452200915,8394452200928) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (85801/4194304:ℚ) (21024843304,21024843308) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw368,pw369,pw370,pw371]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt95 pt36 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half true true

private def box_11001010 : RayRectangle := box_1100101.half false false

private def pw372 := cornerPower qLo qHi (42958567/67108864:ℚ) (4931114126296,4931114126322) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (40927513/67108864:ℚ) (4566739827734,4566739827761) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (49316121/67108864:ℚ) (6136861433196,6136861433219) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (1015527/67108864:ℚ) (13038514605,13038514609) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw236,pw13,![pw372,pw373,pw374,pw375]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt89 pt95 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half false true

private def pw376 := cornerPower qLo qHi (11213427/16777216:ℚ) (5280327110194,5280327110220) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (9758093/16777216:ℚ) (4236149131936,4236149131963) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (13952397/16777216:ℚ) (7466040739485,7466040739503) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (1369485/16777216:ℚ) (188496399330,188496399338) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw376,pw377,pw378,pw379]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt97 pt96 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 false check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half false false

private def pw380 := cornerPower qLo qHi (51525535/67108864:ℚ) (6578302798117,6578302798139) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (49137761/67108864:ℚ) (6101720443424,6101720443448) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (40749153/67108864:ℚ) (4535236739999,4535236740027) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (7194721/67108864:ℚ) (290373758912,290373758922) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw236,pw3,![pw380,pw381,pw382,pw383]⟩

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_leaf box_1100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt92 pt97 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half false true

private def pw384 := cornerPower qLo qHi (13355169/16777216:ℚ) (6965895581483,6965895581503) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (11810655/16777216:ℚ) (5732960447050,5732960447075) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (3422047/16777216:ℚ) (804800278956,804800278973) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw384,pw385,pw385,pw386]⟩

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_leaf box_1100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt99 pt98 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 false check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def box_11010000 : RayRectangle := box_1101000.half true false

private def box_110100000 : RayRectangle := box_11010000.half false false

private def pw387 := cornerPower qLo qHi (93575365/134217728:ℚ) (5645705687555,5645705687580) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (107751227/134217728:ℚ) (7060153412300,7060153412319) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (49030971/134217728:ℚ) (2026905347594,2026905347619) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (18077893/134217728:ℚ) (416901316029,416901316041) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw387,pw388,pw389,pw390]⟩

private def pw391 := cornerPower qLo qHi (102142333/134217728:ℚ) (6486597250873,6486597250894) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (115961475/134217728:ℚ) (7931603212285,7931603212300) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (40464003/134217728:ℚ) (1495013040999,1495013041022) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (9867645/134217728:ℚ) (159695349356,159695349363) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw55,pw261,![pw391,pw392,pw393,pw394]⟩

private theorem check_110100000 : CornerCheck form profiles criticalQ box_110100000 :=
  cornerCheck_leaf box_110100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt72 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_110100001 : RayRectangle := box_11010000.half false true

private def pw395 := cornerPower qLo qHi (52018737/67108864:ℚ) (6678382899096,6678382899117) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (57033167/67108864:ℚ) (7727136728070,7727136728086) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (23478735/67108864:ℚ) (1892737437564,1892737437589) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (1687089/67108864:ℚ) (29149263373,29149263377) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw38,pw261,![pw395,pw396,pw397,pw398]⟩

private theorem check_110100001 : CornerCheck form profiles criticalQ box_110100001 :=
  cornerCheck_leaf box_110100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt102 pt91 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_11010000 : CornerCheck form profiles criticalQ box_11010000 :=
  cornerCheck_split box_11010000 false check_110100000 check_110100001

private def box_11010001 : RayRectangle := box_1101000.half true true

private def box_110100010 : RayRectangle := box_11010001.half false false

private def pw399 := cornerPower qLo qHi (110709301/134217728:ℚ) (7369809868590,7369809868608) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (124171723/134217728:ℚ) (8839925273258,8839925273269) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (31897035/134217728:ℚ) (1025389784680,1025389784698) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (1657397/134217728:ℚ) (9446783834,9446783837) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw55,pw150,![pw399,pw400,pw401,pw402]⟩

private theorem check_110100010 : CornerCheck form profiles criticalQ box_110100010 :=
  cornerCheck_leaf box_110100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt74 pt102 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_110100011 : RayRectangle := box_11010001.half false true

private def pw403 := cornerPower qLo qHi (56302221/67108864:ℚ) (7570763832486,7570763832503) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (61138291/67108864:ℚ) (8627043110687,8627043110698) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (19195251/67108864:ℚ) (1375423462616,1375423462637) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (2418035/67108864:ℚ) (51569888897,51569888902) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw38,pw150,![pw403,pw404,pw405,pw406]⟩

private theorem check_110100011 : CornerCheck form profiles criticalQ box_110100011 :=
  cornerCheck_leaf box_110100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt104 pt103 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11010001 : CornerCheck form profiles criticalQ box_11010001 :=
  cornerCheck_split box_11010001 false check_110100010 check_110100011

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_split box_1101000 true check_11010000 check_11010001

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw407 := cornerPower qLo qHi (29098681/33554432:ℚ) (7978622698828,7978622698843) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (29621575/33554432:ℚ) (8207055387042,8207055387056) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (12844359/33554432:ℚ) (2182786558958,2182786558983) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (4455751/33554432:ℚ) (407623252284,407623252296) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw13,pw150,![pw407,pw408,pw409,pw410]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt105 pt92 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def box_11010100 : RayRectangle := box_1101010.half true false

private def pw411 := cornerPower qLo qHi (60585705/67108864:ℚ) (8503784716012,8503784716025) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (65243415/67108864:ℚ) (9563018226669,9563018226675) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (14911767/67108864:ℚ) (921768819102,921768819119) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (6523159/67108864:ℚ) (248603771932,248603771941) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw38,pw290,![pw411,pw412,pw413,pw414]⟩

private theorem check_11010100 : CornerCheck form profiles criticalQ box_11010100 :=
  cornerCheck_leaf box_11010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt77 pt105 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11010101 : RayRectangle := box_1101010.half true true

private def pw415 := cornerPower qLo qHi (64869189/67108864:ℚ) (9476225871878,9476225871884) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (69348539/67108864:ℚ) (10534101288655,10534101288662) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (10628283/67108864:ℚ) (538924489675,538924489688) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw415,pw416,pw417,pw417]⟩

private theorem check_11010101 : CornerCheck form profiles criticalQ box_11010101 :=
  cornerCheck_leaf box_11010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt78 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_split box_1101010 true check_11010100 check_11010101

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw418 := cornerPower qLo qHi (33382165/33554432:ℚ) (9918750984898,9918750984902) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (33726699/33554432:ℚ) (10081493387398,10081493387402) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (8560875/33554432:ℚ) (1147492734864,1147492734883) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw418,pw419,pw420,pw420]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt108 pt106 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def pw421 := cornerPower qLo qHi (15496911/16777216:ℚ) (8817770734489,8817770734499) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (13863217/16777216:ℚ) (7390546361376,7390546361394) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (9668913/16777216:ℚ) (4174952313609,4174952313637) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (5474609/16777216:ℚ) (1694832869120,1694832869143) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw3,pw150,![pw421,pw422,pw423,pw424]⟩

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_leaf box_110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt106 pt100 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half true true

private def pw425 := cornerPower qLo qHi (17638653/16777216:ℚ) (10825945458229,10825945458238) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (15915779/16777216:ℚ) (9198500684413,9198500684421) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (7527171/16777216:ℚ) (2807329523403,2807329523430) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw425,pw426,pw427,pw427]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt109 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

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

private def box_1110000 : RayRectangle := box_111000.half true false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def pw428 := cornerPower qLo qHi (19214241/33554432:ℚ) (4132742312818,4132742312845) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (16437343/33554432:ℚ) (3226941985223,3226941985250) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (31117407/33554432:ℚ) (8873563044135,8873563044146) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (339873/33554432:ℚ) (6900779101,6900779104) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw3,pw55,![pw428,pw429,pw430,pw431]⟩

private def pw432 := cornerPower qLo qHi (10554691/16777216:ℚ) (4797198256378,4797198256405) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (7271101/16777216:ℚ) (2657473011719,2657473011745) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (18805437/16777216:ℚ) (11982745704028,11982745704046) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (3076797/16777216:ℚ) (679959826730,679959826745) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw150,pw55,![pw432,pw433,pw434,pw435]⟩

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_leaf box_11100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt112 pt42 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def pw436 := cornerPower qLo qHi (22180253/33554432:ℚ) (5188598420985,5188598421011) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (15568483/33554432:ℚ) (2960801610752,2960801610779) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (36540003/33554432:ℚ) (11446513658669,11446513658682) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (7179875/33554432:ℚ) (868273992322,868273992340) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw150,pw38,![pw436,pw437,pw438,pw439]⟩

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_leaf box_11100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt96 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half true true

private def box_11100010 : RayRectangle := box_1110001.half false false

private def pw440 := cornerPower qLo qHi (42465365/67108864:ℚ) (4841685622280,4841685622306) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (33032107/67108864:ℚ) (3251467527977,3251467528005) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (66586539/67108864:ℚ) (9876919551918,9876919551921) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (7866283/67108864:ℚ) (334490320066,334490320076) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw261,pw38,![pw440,pw441,pw442,pw443]⟩

private def pw444 := cornerPower qLo qHi (46748849/67108864:ℚ) (5638280511197,5638280511222) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (37137231/67108864:ℚ) (3914818235163,3914818235190) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (62303055/67108864:ℚ) (8888989574398,8888989574408) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (11971407/67108864:ℚ) (650791823261,650791823276) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw261,pw13,![pw444,pw445,pw446,pw447]⟩

private theorem check_11100010 : CornerCheck form profiles criticalQ box_11100010 :=
  cornerCheck_leaf box_11100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt98 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_11100011 : RayRectangle := box_1110001.half false true

private def pw448 := cornerPower qLo qHi (24321995/33554432:ℚ) (6004825429137,6004825429160) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (17621045/33554432:ℚ) (3602940520487,3602940520515) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (34398261/33554432:ℚ) (10401509016764,10401509016770) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (9232437/33554432:ℚ) (1293402978936,1293402978957) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw150,pw13,![pw448,pw449,pw450,pw451]⟩

private theorem check_11100011 : CornerCheck form profiles criticalQ box_11100011 :=
  cornerCheck_leaf box_11100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt116 pt114 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_split box_1110001 false check_11100010 check_11100011

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def box_1110010 : RayRectangle := box_111001.half true false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def pw452 := cornerPower qLo qHi (23004523/33554432:ℚ) (5497516518302,5497516518327) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (12647061/33554432:ℚ) (2129883502150,2129883502175) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (44104341/33554432:ℚ) (15423569298307,15423569298355) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw0,pw55,![pw452,pw453,pw454,pw453]⟩

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_leaf box_11100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt113 pt43 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11100101 : RayRectangle := box_1110010.half true true

private def pw455 := cornerPower qLo qHi (12037697/16777216:ℚ) (5908614724183,5908614724207) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (6836671/16777216:ℚ) (2410251735464,2410251735490) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (21516735/16777216:ℚ) (14834245466758,14834245466801) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw455,pw456,pw457,pw456]⟩

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_leaf box_11100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt114 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half true true

private def pw458 := cornerPower qLo qHi (1638571/2097152:ℚ) (6763135004653,6763135004674) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (982869/2097152:ℚ) (3008392671490,3008392671517) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (2555733/2097152:ℚ) (13681238395628,13681238395660) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw458,pw459,pw460,pw459]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt117 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 true check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw461 := cornerPower qLo qHi (6142149/8388608:ℚ) (6101608456651,6101608456675) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (5392187/8388608:ℚ) (4963707058897,4963707058923) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (6440763/8388608:ℚ) (6578417937530,6578417937552) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (1197883/8388608:ℚ) (457372482251,457372482264) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw3,pw236,![pw461,pw462,pw463,pw464]⟩

private def pw465 := cornerPower qLo qHi (26463737/33554432:ℚ) (6864238981806,6864238981827) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (19673607/33554432:ℚ) (4290434176223,4290434176251) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (32256519/33554432:ℚ) (9393897105258,9393897105265) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (11284999/33554432:ℚ) (1777948124361,1777948124385) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw150,pw236,![pw465,pw466,pw467,pw468]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt121 pt117 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw469 := cornerPower qLo qHi (28605479/33554432:ℚ) (7765350111693,7765350111709) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (21726169/33554432:ℚ) (5021249466803,5021249466829) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (30114777/33554432:ℚ) (8424690031498,8424690031511) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (13337561/33554432:ℚ) (2317114902740,2317114902766) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw150,pw3,![pw469,pw470,pw471,pw472]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_leaf box_1110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt100 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw473 := cornerPower qLo qHi (14179439/16777216:ℚ) (7659515453694,7659515453711) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (8889233/16777216:ℚ) (3654089738757,3654089738785) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (19374993/16777216:ℚ) (12563032519397,12563032519419) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw0,pw236,![pw473,pw474,pw475,pw474]⟩

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_leaf box_1110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt122 pt120 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw476 := cornerPower qLo qHi (7625155/8388608:ℚ) (8596411844441,8596411844453) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (4957757/8388608:ℚ) (4344973907626,4344973907653) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (9152061/8388608:ℚ) (11480414160280,11480414160294) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw476,pw477,pw478,pw477]⟩

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_leaf box_1110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt123 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw479 := cornerPower qLo qHi (32888963/33554432:ℚ) (9687490368745,9687490368750) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (25831293/33554432:ℚ) (6606057090501,6606057090523) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (17442685/33554432:ℚ) (3545310013112,3545310013140) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw150,pw150,![pw479,pw480,pw480,pw481]⟩

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_leaf box_111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt110 pt123 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_111101 : RayRectangle := box_11110.half false true

private def pw482 := cornerPower qLo qHi (4348013/4194304:ℚ) (10587037144049,10587037144056) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (2992019/4194304:ℚ) (5854543568320,5854543568344) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (4040595/4194304:ℚ) (9425415293082,9425415293088) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw0,pw150,![pw482,pw483,pw484,pw483]⟩

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_leaf box_111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt126 pt125 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def pw485 := cornerPower qLo qHi (37172447/33554432:ℚ) (11762111130490,11762111130506) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (29936417/33554432:ℚ) (8345742755873,8345742755886) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (21547809/33554432:ℚ) (4956071641437,4956071641464) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw150,pw0,![pw485,pw486,pw487,pw487]⟩

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_leaf box_111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt111 pt126 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_111111 : RayRectangle := box_11111.half false true

private def pw488 := cornerPower qLo qHi (9766897/8388608:ℚ) (12726625188313,12726625188336) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (7010319/8388608:ℚ) (7524000463520,7524000463537) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw488,pw489,pw489,pw489]⟩

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_leaf box_111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt128 pt127 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(3/8:ℚ), (5/24:ℚ), (5/24:ℚ), (5/24:ℚ)], ![(3/8:ℚ), (101/400:ℚ), (101/400:ℚ), (3/25:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (1/8:ℚ), (1/8:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (13/100:ℚ), (3/25:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (9/50:ℚ), (9/50:ℚ)], ![(23/50:ℚ), (21/100:ℚ), (21/100:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (3/10:ℚ), (3/25:ℚ), (3/25:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(69299017/200000000:ℚ), (325540779/1000000000:ℚ), (40995517/125000000:ℚ)], ![(322416111/1000000000:ℚ), (159359169/500000000:ℚ), (358865551/1000000000:ℚ)], ![(7322253/31250000:ℚ), (95710201/250000000:ℚ), (3828471/10000000:ℚ)], ![(234503743/1000000000:ℚ), (95571767/250000000:ℚ), (383209189/1000000000:ℚ)], ![(113655043/500000000:ℚ), (192990039/500000000:ℚ), (96677459/250000000:ℚ)], ![(41203703/125000000:ℚ), (334580091/1000000000:ℚ), (67158057/200000000:ℚ)], ![(151745649/500000000:ℚ), (314915891/1000000000:ℚ), (381592811/1000000000:ℚ)], ![(113655043/500000000:ℚ), (193442033/500000000:ℚ), (48225731/125000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) (cornerShift 2 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaBroadInteriorFirstChart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
      let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(3/8:ℚ), (5/24:ℚ), (5/24:ℚ), (5/24:ℚ)], ![(3/8:ℚ), (101/400:ℚ), (101/400:ℚ), (3/25:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (1/8:ℚ), (1/8:ℚ)], ![(3/8:ℚ), (3/8:ℚ), (13/100:ℚ), (3/25:ℚ)], ![(19/50:ℚ), (19/50:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (9/50:ℚ), (9/50:ℚ)], ![(23/50:ℚ), (21/100:ℚ), (21/100:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (3/10:ℚ), (3/25:ℚ), (3/25:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(69299017/200000000:ℚ), (325540779/1000000000:ℚ), (40995517/125000000:ℚ)], ![(322416111/1000000000:ℚ), (159359169/500000000:ℚ), (358865551/1000000000:ℚ)], ![(7322253/31250000:ℚ), (95710201/250000000:ℚ), (3828471/10000000:ℚ)], ![(234503743/1000000000:ℚ), (95571767/250000000:ℚ), (383209189/1000000000:ℚ)], ![(113655043/500000000:ℚ), (192990039/500000000:ℚ), (96677459/250000000:ℚ)], ![(41203703/125000000:ℚ), (334580091/1000000000:ℚ), (67158057/200000000:ℚ)], ![(151745649/500000000:ℚ), (314915891/1000000000:ℚ), (381592811/1000000000:ℚ)], ![(113655043/500000000:ℚ), (193442033/500000000:ℚ), (48225731/125000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 2 HlawkaBroadInteriorFirstChart2.center x y, ?_⟩
  intro j
  have H := HlawkaBroadInteriorFirstChart2.verified x y hx hy j
  fin_cases j <;> exact H

#print axioms solution
