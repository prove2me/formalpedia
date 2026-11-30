-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:04:52.387632+00:00
-- url     : https://prove2.me/submissions/c15070a8-facd-4e27-8fa2-5028dc96cd11

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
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
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem taylor_lower_of_derivatives {f df ddf : ℝ → ℝ} {m : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m≤ddf t) :
    f 0+df 0+m/2≤f 1 := by
  let g := fun t : ℝ => f t-(f 0+df 0*t+(m/2)*t^2)
  let dg := fun t : ℝ => df t-df 0-m*t
  have hZero : (0:ℝ)∈Icc 0 1 := by norm_num
  have hOne : (1:ℝ)∈Icc 0 1 := by norm_num
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t-m) t := by
    have H := (((h₂ t ht).sub_const (df 0)).sub ((hasDerivAt_id t).const_mul m))
    convert H using 1 <;> first | rfl | (funext x; rfl) | simp
  have mono₁ : MonotoneOn dg (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(step₁ t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (hm t (interior_subset ht))
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have linear := ((hasDerivAt_id t).const_mul (df 0)).const_add (f 0)
    have quadratic := ((hasDerivAt_id t).pow 2).const_mul (m/2)
    convert (h₁ t ht).sub (linear.add quadratic) using 1 <;>
      first | rfl | simp [dg]; ring
  have mono₂ : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₂ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₂ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(step₂ t ht').deriv]
    have H := mono₁ hZero ht' ht'.1
    simpa only [dg,sub_self,mul_zero,sub_zero] using H
  have H := mono₂ hZero hOne zero_le_one
  simpa only [g,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_self,
    mul_one,one_pow,sub_nonneg] using H

theorem taylor_lower_of_linear_curvature {f df ddf : ℝ → ℝ} {m c : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m-c*t≤ddf t) :
    f 0+df 0+m/2-c/6≤f 1 := by
  let g := fun t : ℝ => f t+(c/6)*t^3
  let dg := fun t : ℝ => df t+(c/2)*t^2
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have H := (h₁ t ht).add (((hasDerivAt_id t).pow 3).const_mul (c/6))
    convert H using 1 <;> first | rfl | (norm_num [dg]; ring)
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t+c*t) t := by
    have H := (h₂ t ht).add (((hasDerivAt_id t).pow 2).const_mul (c/2))
    convert H using 1 <;> first | rfl | (norm_num; ring)
  have bound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : m≤ddf t+c*t := by
    linarith only [hm t ht]
  have H := taylor_lower_of_derivatives step₁ step₂ bound
  norm_num [g,dg] at H
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2100000

theorem hasDerivAt_signedMoment_away (q : ℝ) {x : ℝ} (hx : x≠0) :
    HasDerivAt (signedMoment q) ((q-1)*|x|^(q-2)) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have H := ((Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl (neg_ne_zero.mpr hx))).comp x
      (hasDerivAt_id x).neg).neg
    simp only [Function.comp_apply,id_eq,neg_mul,one_mul,mul_neg,mul_one,neg_neg,
      show q-1-1=q-2 by ring] at H
    rw [abs_of_neg h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact if_neg (not_le.mpr hy)
  · have H := Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hx)
    rw [show q-1-1=q-2 by ring] at H
    rw [abs_of_pos h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact if_pos (show (0:ℝ)≤y from hy.le)

noncomputable def momentRayValue {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*moment q (x i+t*y i)

noncomputable def momentRaySlope {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*(q*signedMoment q (x i+t*y i)*y i)

noncomputable def momentRayCurvature {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*|x i+t*y i|^(q-2)*(y i)^2

theorem hasDerivAt_momentRayValue {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w x y : ι → ℝ) (t : ℝ) :
    HasDerivAt (momentRayValue q w x y) (momentRaySlope q w x y t) t := by
  apply HasDerivAt.fun_sum (u:=Finset.univ)
  intro i _
  have ha : HasDerivAt (fun d : ℝ => x i+d*y i) (y i) t := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (y i)).const_add (x i))
  exact ((hasDerivAt_moment hq _).comp t ha).const_mul (w i)

theorem hasDerivAt_momentRaySlope {ι : Type*} [Fintype ι] {q : ℝ}
    (w x y : ι → ℝ) {t : ℝ} (hne : ∀ i,x i+t*y i≠0) :
    HasDerivAt (momentRaySlope q w x y) (q*(q-1)*momentRayCurvature q w x y t) t := by
  have H (i : ι) :
      HasDerivAt (fun d : ℝ => w i*(q*signedMoment q (x i+d*y i)*y i))
        (q*(q-1)*(w i*|x i+t*y i|^(q-2)*(y i)^2)) t := by
    have ha : HasDerivAt (fun d : ℝ => x i+d*y i) (y i) t := by
      simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (y i)).const_add (x i))
    have J := ((((hasDerivAt_signedMoment_away q (hne i)).comp t ha).const_mul q).mul_const (y i)).const_mul (w i)
    convert J using 1 <;> first | rfl | ring
  unfold momentRaySlope momentRayCurvature
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => H i)

theorem momentRay_deficit_taylor {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℝ} (hq : 1<q)
    (a x y : ι → ℝ) (w v z : κ → ℝ) {B : ℝ}
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, (∀ i,x i+t*y i≠0) ∧ (∀ i,v i+t*z i≠0))
    (hcurv : ∀ t ∈ Icc (0:ℝ) 1, B≤momentRayCurvature q a x y t-momentRayCurvature q w v z t) :
    momentRayValue q a x y 0-momentRayValue q w v z 0+
      (momentRaySlope q a x y 0-momentRaySlope q w v z 0)+q*(q-1)*B/2≤
      momentRayValue q a x y 1-momentRayValue q w v z 1 := by
  refine taylor_lower_of_derivatives
    (fun t _ => (hasDerivAt_momentRayValue hq a x y t).sub (hasDerivAt_momentRayValue hq w v z t))
    (ddf:=fun t => q*(q-1)*momentRayCurvature q a x y t-q*(q-1)*momentRayCurvature q w v z t)
    (fun t ht => (hasDerivAt_momentRaySlope a x y (hpos t ht).1).sub
      (hasDerivAt_momentRaySlope w v z (hpos t ht).2)) ?_
  intro t ht
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left (hcurv t ht) (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le))

theorem momentRay_deficit_taylor_linear {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℝ} (hq : 1<q)
    (a x y : ι → ℝ) (w v z : κ → ℝ) {B E : ℝ}
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, (∀ i,x i+t*y i≠0) ∧ (∀ i,v i+t*z i≠0))
    (hcurv : ∀ t ∈ Icc (0:ℝ) 1, B-E*t≤momentRayCurvature q a x y t-momentRayCurvature q w v z t) :
    momentRayValue q a x y 0-momentRayValue q w v z 0+
      (momentRaySlope q a x y 0-momentRaySlope q w v z 0)+q*(q-1)*(B-E/3)/2≤
      momentRayValue q a x y 1-momentRayValue q w v z 1 := by
  let C := q*(q-1)
  have hC : 0≤C := mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le)
  have lower (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      C*B-(C*E)*t≤C*momentRayCurvature q a x y t-C*momentRayCurvature q w v z t := by
    have H := mul_le_mul_of_nonneg_left (hcurv t ht) hC
    linarith only [H]
  have H := taylor_lower_of_linear_curvature
    (fun t _ => (hasDerivAt_momentRayValue hq a x y t).sub (hasDerivAt_momentRayValue hq w v z t))
    (fun t ht => (hasDerivAt_momentRaySlope a x y (hpos t ht).1).sub
      (hasDerivAt_momentRaySlope w v z (hpos t ht).2)) lower
  simp only [C,Pi.sub_apply] at H
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

def CornerChart.diag (f : CornerChart) (i : Fin 4) : ℚ := f.offsets i+f.horizontal i+f.vertical i

def CornerChart.diagonalLower (f : CornerChart) (d : ℚ) (i : Fin 4) : ℚ :=
  1-d*(max 0 (f.diag i*f.horizontal i)+max 0 (f.diag i*f.vertical i))

def CornerChart.diagonalGram (f : CornerChart) (p : CornerProfile) (d : ℚ) (s t : Fin 4 → ℚ) : ℚ :=
  ∑ i, (p.weight i/f.diagonalLower d i)*s i*t i

def CornerChart.diagonalMatrix (f : CornerChart) (p : CornerProfile) (d : ℚ) : ℚ × ℚ × ℚ :=
  ⟨p.horizontal-f.diagonalGram p d f.horizontal f.horizontal,
   -f.diagonalGram p d f.horizontal f.vertical,
   p.vertical-f.diagonalGram p d f.vertical f.vertical⟩

def CornerChart.DiagonalValid (f : CornerChart) (p : CornerProfile) (d : ℚ) : Prop :=
  let M := f.diagonalMatrix p d
  p.Nonneg ∧ (∀ i,|f.diag i|=1) ∧ (∀ i,0<f.diagonalLower d i) ∧
    (∑ i,p.weight i)=p.constant+p.horizontal+p.vertical ∧
    (∑ i,p.weight i*f.diag i*f.horizontal i)=p.horizontal ∧
    (∑ i,p.weight i*f.diag i*f.vertical i)=p.vertical ∧ 0<M.1 ∧ M.2.1^2≤M.1*M.2.2

instance (f : CornerChart) (p : CornerProfile) (d : ℚ) : Decidable (f.DiagonalValid p d) := by
  unfold CornerChart.DiagonalValid
  infer_instance

private theorem quadratic_nonnegative {A B C : ℝ} (ha : 0<A) (hD : B^2≤A*C) (u v : ℝ) :
    0≤A*u^2+2*B*u*v+C*v^2 := by
  have h := add_nonneg (sq_nonneg (A*u+B*v)) (mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg v))
  rw [show (A*u+B*v)^2+(A*C-B^2)*v^2=A*(A*u^2+2*B*u*v+C*v^2) by ring] at h
  exact (mul_nonneg_iff_of_pos_left ha).mp h

private theorem matrix_difference {f : CornerChart} {p : CornerProfile} {d : ℚ}
    (H : f.DiagonalValid p d) (s t : ℝ) :
    (∑ i,(p.weight i:ℝ)/(f.diagonalLower d i:ℝ)*((f.horizontal i:ℝ)*s+(f.vertical i:ℝ)*t)^2)
      ≤ (p.horizontal:ℝ)*s^2+(p.vertical:ℝ)*t^2 := by
  have hA : (0:ℝ)<(f.diagonalMatrix p d).1 := by exact_mod_cast H.2.2.2.2.2.2.1
  have hD : (((f.diagonalMatrix p d).2.1:ℚ):ℝ)^2≤
      ((f.diagonalMatrix p d).1:ℝ)*((f.diagonalMatrix p d).2.2:ℝ) := by
    exact_mod_cast H.2.2.2.2.2.2.2
  have P := quadratic_nonnegative hA hD s t
  simp only [CornerChart.diagonalMatrix,CornerChart.diagonalGram,Rat.cast_sub,Rat.cast_neg,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_div] at P
  rw [←sub_nonneg]
  convert P using 1
  simp only [Fin.sum_univ_four]
  ring

private theorem directional_loss {d u a : ℝ} (hl : -d≤u) (hh : u≤0) :
    -(d*max 0 a)≤a*u := by
  calc
    _ = (-d)*max 0 a := by ring
    _ ≤ u*max 0 a := mul_le_mul_of_nonneg_right hl (le_max_left _ _)
    _ ≤ u*a := mul_le_mul_of_nonpos_left (le_max_right _ _) hh
    _ = _ := mul_comm _ _

private theorem row_lower {f : CornerChart} {d : ℚ} {i : Fin 4}
    (habs : |(f.diag i:ℝ)|=1) (hd : 0≤d) {u v t : ℝ}
    (hu : -(d:ℝ)≤u ∧ u≤0) (hv : -(d:ℝ)≤v ∧ v≤0) (ht : t∈Icc (0:ℝ) 1) :
    (f.diagonalLower d i:ℝ)≤|(f.diag i:ℝ)+t*((f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v)| := by
  let x : ℝ := f.diag i
  let a : ℝ := f.horizontal i
  let b : ℝ := f.vertical i
  let m : ℝ := (d:ℝ)*(max 0 (x*a)+max 0 (x*b))
  have hm : 0≤m := mul_nonneg (by exact_mod_cast hd) (add_nonneg (le_max_left _ _) (le_max_left _ _))
  have h₀ := directional_loss hu.1 hu.2 (a:=x*a)
  have h₁ := directional_loss hv.1 hv.2 (a:=x*b)
  have h₂ : -m≤x*(a*u+b*v) := by dsimp [m]; linarith only [h₀,h₁]
  have h₃ := (mul_le_mul_of_nonpos_right ht.2 (neg_nonpos.mpr hm)).trans
    (mul_le_mul_of_nonneg_left h₂ ht.1)
  change |x|=1 at habs
  have hx : x^2=1 := by rw [←sq_abs,habs]; norm_num
  have h₄ : 1-m≤x*(x+t*(a*u+b*v)) := by nlinarith only [hx,h₃]
  have h₅ : (f.diagonalLower d i:ℝ)=1-m := by
    unfold CornerChart.diagonalLower m
    push_cast
    rfl
  rw [h₅]
  calc
    _ ≤ x*(x+t*(a*u+b*v)) := h₄
    _ ≤ |x*(x+t*(a*u+b*v))| := le_abs_self _
    _ = _ := by rw [abs_mul,habs,one_mul]

private theorem inner_curvature_bound {q : ℝ} (hq : 1<q) (hq₂ : q≤2)
    {m a : ℝ} (hm : 0<m) (hm₁ : m≤1) (h : m≤|a|) : |a|^(q-2)≤1/m := by
  calc
    _ ≤ m^(q-2) := Real.rpow_le_rpow_of_nonpos hm h (sub_nonpos.mpr hq₂)
    _ ≤ m^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by linarith only [hq])
    _ = _ := by rw [Real.rpow_neg_one,one_div]

private theorem outer_point_bounds {d u t : ℝ} (hd : d<1)
    (hu : -d≤u ∧ u≤0) (ht : t∈Icc (0:ℝ) 1) : 0<1+t*u ∧ 1+t*u≤1 := by
  have h₁ := mul_le_mul_of_nonpos_right ht.2 hu.2
  have h₂ := mul_nonpos_of_nonneg_of_nonpos ht.1 hu.2
  constructor <;> linarith only [hd,hu.1,h₁,h₂]

theorem cornerDiagonal_sound {q x y : ℝ} {f : CornerChart} {p : CornerProfile} {d : ℚ}
    (hq : 1<q) (hq₂ : q≤2) (hd : 0≤d) (hd₁ : d<1) (H : f.DiagonalValid p d)
    (hx : 1-(d:ℝ)≤x ∧ x≤1) (hy : 1-(d:ℝ)≤y ∧ y≤1) : f.residual p q x y≤0 := by
  let u := x-1
  let v := y-1
  let a : Fin 2 → ℝ := ![(p.horizontal:ℝ),(p.vertical:ℝ)]
  let ones : Fin 2 → ℝ := fun _ => 1
  let direction : Fin 2 → ℝ := ![u,v]
  let w : Fin 4 → ℝ := fun i => p.weight i
  let b : Fin 4 → ℝ := fun i => f.diag i
  let z : Fin 4 → ℝ := fun i => (f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v
  let m : Fin 4 → ℝ := fun i => f.diagonalLower d i
  have hu : -(d:ℝ)≤u ∧ u≤0 := by dsimp [u]; constructor <;> linarith only [hx.1,hx.2]
  have hv : -(d:ℝ)≤v ∧ v≤0 := by dsimp [v]; constructor <;> linarith only [hy.1,hy.2]
  have hd' : (d:ℝ)<1 := by exact_mod_cast hd₁
  have hb (i : Fin 4) : |b i|=1 := by dsimp [b]; exact_mod_cast H.2.1 i
  have hM (i : Fin 4) : 0<m i := by dsimp [m]; exact_mod_cast H.2.2.1 i
  have hM₁ (i : Fin 4) : m i≤1 := by
    have h := mul_nonneg hd (add_nonneg (le_max_left 0 (f.diag i*f.horizontal i))
      (le_max_left 0 (f.diag i*f.vertical i)))
    dsimp [m]
    exact_mod_cast (sub_le_self 1 h : f.diagonalLower d i≤1)
  have hA (i : Fin 2) : 0≤a i := by
    fin_cases i
    · change (0:ℝ)≤(p.horizontal:ℝ)
      exact_mod_cast H.1.2.1
    · change (0:ℝ)≤(p.vertical:ℝ)
      exact_mod_cast H.1.2.2
  have hw (i : Fin 4) : 0≤w i := by dsimp [w]; exact_mod_cast H.1.1 i
  have hSides (i : Fin 2) : -(d:ℝ)≤direction i ∧ direction i≤0 := by
    fin_cases i
    · exact hu
    · exact hv
  have hOuter (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : Fin 2) :
      0<ones i+t*direction i ∧ ones i+t*direction i≤1 :=
    outer_point_bounds hd' (hSides i) ht
  have hInner (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : Fin 4) : m i≤|b i+t*z i| :=
    row_lower (hb i) hd hu hv ht
  have hCurv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      0≤momentRayCurvature q a ones direction t-momentRayCurvature q w b z t := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ i,w i/m i*(z i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [div_eq_mul_inv]
        have h := inner_curvature_bound hq hq₂ (hM i) (hM₁ i) (hInner t ht i)
        rw [one_div] at h
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hw i)) (sq_nonneg _)
      _ ≤ (p.horizontal:ℝ)*u^2+(p.vertical:ℝ)*v^2 := matrix_difference H u v
      _ = ∑ i,a i*(direction i)^2 := by rw [Fin.sum_univ_two]; rfl
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨hl,hh⟩ := hOuter t ht i
        have h : (1:ℝ)≤|ones i+t*direction i|^(q-2) := by
          rw [abs_of_pos hl,←Real.rpow_zero (ones i+t*direction i)]
          exact Real.rpow_le_rpow_of_exponent_ge hl hh (sub_nonpos.mpr hq₂)
        have hwq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hA i)) (sq_nonneg (direction i))
        simpa only [mul_one] using hwq
  have hz (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      (∀ i,ones i+t*direction i≠0) ∧ (∀ i,b i+t*z i≠0) :=
    ⟨fun i => (hOuter t ht i).1.ne',fun i => abs_pos.mp ((hM i).trans_le (hInner t ht i))⟩
  have hT := momentRay_deficit_taylor hq a ones direction w b z hz hCurv
  have hMoment (i : Fin 4) : moment q (b i)=1 := by unfold moment; rw [hb,Real.one_rpow]
  have hSigned (i : Fin 4) : signedMoment q (b i)=b i := by
    rcases le_total 0 (b i) with h | h
    · have hB : b i=1 := by simpa only [abs_of_nonneg h] using hb i
      rw [hB]
      norm_num [signedMoment]
    · have hB : b i= -1 := by have J := hb i; rw [abs_of_nonpos h] at J; linarith only [J]
      rw [hB]
      norm_num [signedMoment]
  have hMass : (∑ i,w i)=(p.constant:ℝ)+(p.horizontal:ℝ)+(p.vertical:ℝ) := by
    dsimp [w]
    exact_mod_cast H.2.2.2.1
  have gX : (∑ i,w i*b i*(f.horizontal i:ℝ))=(p.horizontal:ℝ) := by
    dsimp [w,b]
    exact_mod_cast H.2.2.2.2.1
  have gY : (∑ i,w i*b i*(f.vertical i:ℝ))=(p.vertical:ℝ) := by
    dsimp [w,b]
    exact_mod_cast H.2.2.2.2.2.1
  have hStart : momentRayValue q a ones direction 0-momentRayValue q w b z 0= -(p.constant:ℝ) := by
    simp only [momentRayValue,zero_mul,add_zero,hMoment,mul_one,hMass]
    rw [Fin.sum_univ_two]
    simp [a,ones,moment]
  have hSlope : momentRaySlope q a ones direction 0=momentRaySlope q w b z 0 := by
    simp only [momentRaySlope,zero_mul,add_zero,hSigned]
    have hOut : (∑ i,a i*(q*signedMoment q (ones i)*direction i))=q*((p.horizontal:ℝ)*u+(p.vertical:ℝ)*v) := by
      rw [Fin.sum_univ_two]
      simp [a,ones,direction,signedMoment]
      ring
    rw [hOut,←gX,←gY]
    simp only [Fin.sum_univ_four,z]
    ring
  have hIn (i : Fin 4) : b i+z i=(f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y := by
    dsimp [b,z,u,v,CornerChart.diag]
    push_cast
    ring
  have hEnd : momentRayValue q a ones direction 1=(p.horizontal:ℝ)*moment q x+(p.vertical:ℝ)*moment q y := by
    simp only [momentRayValue,Fin.sum_univ_two,one_mul]
    dsimp [a,ones,direction,u,v]
    rw [show (1:ℝ)+(x-1)=x by ring,show (1:ℝ)+(y-1)=y by ring]
  rw [hStart,hSlope,sub_self,hEnd] at hT
  simp only [momentRayValue,one_mul,hIn,w,mul_zero,zero_div,add_zero] at hT
  unfold CornerChart.residual
  linarith only [hT]

def RayRectangle.Diagonal (D : RayRectangle) (d : ℚ) : Prop :=
  1-d≤D.horizontal.lo ∧ D.horizontal.hi≤1 ∧ 1-d≤D.vertical.lo ∧ D.vertical.hi≤1

instance (D : RayRectangle) (d : ℚ) : Decidable (D.Diagonal d) := by
  unfold RayRectangle.Diagonal
  infer_instance

theorem cornerCheck_diagonal {f : CornerChart} {ps : List CornerProfile} {q : ℝ} {d : ℚ}
    (rect : RayRectangle) (hq : 1<q) (hq₂ : q≤2) (hd : 0≤d) (hd₁ : d<1)
    (hr : rect.Diagonal d) (H : ps.Forall (fun p => f.DiagonalValid p d)) : CornerCheck f ps q rect := by
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hp
  have h₀ : 1-(d:ℝ)≤rect.horizontal.lo := by exact_mod_cast hr.1
  have h₁ : (rect.horizontal.hi:ℝ)≤1 := by exact_mod_cast hr.2.1
  have h₂ : 1-(d:ℝ)≤rect.vertical.lo := by exact_mod_cast hr.2.2.1
  have h₃ : (rect.vertical.hi:ℝ)≤1 := by exact_mod_cast hr.2.2.2
  exact cornerDiagonal_sound hq hq₂ hd hd₁ (List.forall_iff_forall_mem.mp H p hp)
    ⟨h₀.trans hx.1,hx.2.trans h₁⟩ ⟨h₂.trans hy.1,hy.2.trans h₃⟩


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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox011Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(467509/500000:ℚ), (414027/500000:ℚ), (-11923/15625:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)] ![(10592509/50000000:ℚ), (16289027/50000000:ℚ), (180613/390625:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)] ![(10592509/50000000:ℚ), (15289027/50000000:ℚ), (376851/781250:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (17/50:ℚ), (7/50:ℚ), (3/100:ℚ)] ![(8467509/50000000:ℚ), (18414027/50000000:ℚ), (180613/390625:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (9/25:ℚ), (7/50:ℚ), (1/100:ℚ)] ![(7467509/50000000:ℚ), (18414027/50000000:ℚ), (376851/781250:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)] ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)] ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (33/100:ℚ), (7/50:ℚ), (3/100:ℚ)] ![(17/100:ℚ), (9/25:ℚ), (47/100:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (7/20:ℚ), (7/50:ℚ), (1/100:ℚ)] ![(3/20:ℚ), (9/25:ℚ), (49/100:ℚ)]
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

private def diagRadius : ℚ := (1/256:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (414027/500000:ℚ) (7415254274797,7415254274815) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (585973/500000:ℚ) (12859259595555,12859259595579) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (193643/500000:ℚ) (2223544616887,2223544616913) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (443643/500000:ℚ) (8273376714652,8273376714666) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (556357/500000:ℚ) (11844485239517,11844485239534) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (795563/1000000:ℚ) (6959418107962,6959418107982) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (204437/1000000:ℚ) (807723391068,807723391085) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (1795563/1000000:ℚ) (25287069028849,25287069029009) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (70959/200000:ℚ) (1935223809042,1935223809067) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (170959/200000:ℚ) (7798369026486,7798369026502) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (29041/200000:ℚ) (469647716812,469647716824) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (270959/200000:ℚ) (16181347601350,16181347601406) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (64/115:ℚ) (7840893250577,7840893250629) (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_sharp box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw21 := cornerPower qLo qHi (26741/500000:ℚ) (96439910832,96439910838) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (473259/500000:ℚ) (9165690026726,9165690026734) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (526741/500000:ℚ) (10860833003270,10860833003280) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw21,pw22,pw23,pw21]⟩

private def pw24 := cornerPower qLo qHi (742081/2000000:ℚ) (2077537793999,2077537794024) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1742081/2000000:ℚ) (8034577252742,8034577252756) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (1257919/2000000:ℚ) (4795396271280,4795396271307) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw26,pw25]⟩

private def pw27 := cornerPower qLo qHi (27891/400000:ℚ) (146838135401,146838135408) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (372109/400000:ℚ) (8917606751838,8917606751847) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (227891/400000:ℚ) (4099601534554,4099601534581) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (172109/400000:ℚ) (2627225340390,2627225340417) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_sharp box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw35 := cornerPower qLo qHi (301313/2000000:ℚ) (497899402250,497899402263) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1801313/2000000:ℚ) (8471845293758,8471845293771) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (1198687/2000000:ℚ) (4442469752374,4442469752402) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (1301313/2000000:ℚ) (5060221865603,5060221865629) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (134411/1000000:ℚ) (415529499031,415529499043) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (884411/1000000:ℚ) (8230928048423,8230928048437) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (115589/1000000:ℚ) (327158194512,327158194523) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (1134411/1000000:ℚ) (12212626527781,12212626527800) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (64/87:ℚ) (8803577651100,8803577651132) (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_sharp box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def pw49 := cornerPower qLo qHi (85973/1000000:ℚ) (204646282526,204646282534) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (914027/1000000:ℚ) (8672044911018,8672044911029) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw49,pw50,pw49,pw50]⟩

private def gap4Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_sharp box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw53,pw54] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw55 := cornerPower qLo qHi (11923/15625:ℚ) (6514344918216,6514344918238) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (43173/15625:ℚ) (50071440770896,50071440771442) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw55,pw55,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (5036/15625:ℚ) (1661956172944,1661956172968) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (25697/31250:ℚ) (7333808149139,7333808149158) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (36286/15625:ℚ) (38016138798055,38016138798399) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw57,pw58,pw58,pw59]⟩

private def gap5Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw60 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (64/177:ℚ) (6556004103482,6556004103556) (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_sharp box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw61,pw17,pw62] (by decide +kernel) (gx:=gap5Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw63 := cornerPower qLo qHi (677099/2000000:ℚ) (1796671955707,1796671955730) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (1677099/2000000:ℚ) (7564772364372,7564772364390) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (3677099/2000000:ℚ) (26253274272257,26253274272430) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw63,pw64,pw63,pw65]⟩

private def pw66 := cornerPower qLo qHi (204437/2000000:ℚ) (269241130355,269241130365) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1795563/2000000:ℚ) (8429023009665,8429023009678) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (795563/2000000:ℚ) (2319806035986,2319806036011) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2795563/2000000:ℚ) (17002618795128,17002618795191) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw66,pw67,pw68,pw69]⟩

private def gap6Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw70 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def pw71 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/59:ℚ) (7757534086310,7757534086364) (by decide +kernel)

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_sharp box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt9 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw71,pw72,pw73] (by decide +kernel) (gx:=gap6Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half false true

private def pw74 := cornerPower qLo qHi (1851/15625:ℚ) (340148979485,340148979495) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (13774/15625:ℚ) (8188560024599,8188560024613) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (29399/15625:ℚ) (27232785764231,27232785764417) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw74,pw75,pw75,pw76]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (64/149:ℚ) (7041717942690,7041717942756) (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_sharp box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw46,pw18,pw78] (by decide +kernel) (gx:=gap7Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def box_100000 : RayRectangle := box_10000.half true false

private def pw79 := cornerPower qLo qHi (81837/500000:ℚ) (567789417241,567789417255) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (480663/500000:ℚ) (9394002759752,9394002759759) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (519337/500000:ℚ) (10619865341562,10619865341570) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw43,![pw79,pw80,pw81,pw79]⟩

private def pw82 := cornerPower qLo qHi (359839/2000000:ℚ) (659670308839,659670308854) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (1890161/2000000:ℚ) (9143636901835,9143636901844) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1109839/2000000:ℚ) (3932005525536,3932005525564) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (640161/2000000:ℚ) (1643820571229,1643820571252) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap8Cap : ℚ := 4*(pw86.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private theorem check_100000 : CornerCheck form profiles criticalQ box_100000 :=
  cornerCheck_sharp box_100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt15 pt6 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw88,pw89,pw90] (by decide +kernel) (gx:=gap1Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_100001 : RayRectangle := box_10000.half true true

private def pw91 := cornerPower qLo qHi (136933/500000:ℚ) (1283863966767,1283863966787) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (488067/500000:ℚ) (9624382082094,9624382082099) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (511933/500000:ℚ) (10380898945031,10380898945037) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw91,pw92,pw93,pw91]⟩

private def pw94 := cornerPower qLo qHi (580223/2000000:ℚ) (1406648510065,1406648510087) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (1919777/2000000:ℚ) (9371748312203,9371748312210) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1080223/2000000:ℚ) (3767005542976,3767005543004) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (419777/2000000:ℚ) (842126677310,842126677327) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw98.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private theorem check_100001 : CornerCheck form profiles criticalQ box_100001 :=
  cornerCheck_sharp box_100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw100,pw101,pw102] (by decide +kernel) (gx:=gap1Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_split box_10000 true check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def pw103 := cornerPower qLo qHi (1977/4000:ℚ) (3272781121837,3272781121864) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (4023/4000:ℚ) (10091288490544,10091288490548) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (3977/4000:ℚ) (9909018046810,9909018046814) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw103,pw104,pw105,pw103]⟩

private def pw106 := cornerPower qLo qHi (1020991/2000000:ℚ) (3444912063384,3444912063412) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1979009/2000000:ℚ) (9834161654914,9834161654918) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (20991/2000000:ℚ) (7300694517,7300694520) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw106,pw107,pw106,pw108]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw109 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private def pw110 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_sharp box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw109,pw110,pw111,pw16] (by decide +kernel) (gx:=gap1Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw112 := cornerPower qLo qHi (311401/4000000:ℚ) (174859283805,174859283813) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (3688599/4000000:ℚ) (8794509506395,8794509506405) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1311401/4000000:ℚ) (1707512374370,1707512374393) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (2688599/4000000:ℚ) (5327704706061,5327704706087) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (752169/4000000:ℚ) (707492899856,707492899871) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (3747831/4000000:ℚ) (9019392212556,9019392212565) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1252169/4000000:ℚ) (1586900147219,1586900147242) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (2247831/4000000:ℚ) (4011342038569,4011342038596) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def pw121 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private def pw122 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_sharp box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt16 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw32,pw121,pw122] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw123 := cornerPower qLo qHi (1192937/4000000:ℚ) (1469580460403,1469580460425) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (3807063/4000000:ℚ) (9246363649157,9246363649165) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (1807063/4000000:ℚ) (2838249204443,2838249204470) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw123,pw124,pw123,pw125]⟩

private def pw126 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw127 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_sharp box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw88,pw127,pw127] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def pw128 := cornerPower qLo qHi (39233/200000:ℚ) (756539554739,756539554755) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (185767/200000:ℚ) (8895776004122,8895776004132) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (14233/200000:ℚ) (151664999592,151664999599) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (160767/200000:ℚ) (7074457008101,7074457008120) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw7,pw43,![pw128,pw129,pw130,pw131]⟩

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_sharp box_1001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt9 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw52,pw102,pw71] (by decide +kernel) (gx:=gap4Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw132 := cornerPower qLo qHi (1536829/8000000:ℚ) (731864580824,731864580840) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (7463171/8000000:ℚ) (8957505406682,8957505406692) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (5463171/8000000:ℚ) (5463344433845,5463344433870) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw132,pw133,pw132,pw134]⟩

private def pw135 := cornerPower qLo qHi (483673/1600000:ℚ) (1501426180665,1501426180687) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1516327/1600000:ℚ) (9183905330632,9183905330640) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (283673/1600000:ℚ) (644487551646,644487551661) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (916327/1600000:ℚ) (4133604498569,4133604498596) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw135,pw136,pw137,pw138]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw98.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_sharp box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw32,pw102,pw122] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def pw139 := cornerPower qLo qHi (306357/1000000:ℚ) (1533523168993,1533523169015) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (943643/1000000:ℚ) (9121603389950,9121603389959) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (56357/1000000:ℚ) (104785021587,104785021593) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (693643/1000000:ℚ) (5600238588757,5600238588781) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw139,pw140,pw141,pw142]⟩

private def gap12Cap : ℚ := 4*(pw86.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw143 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_sharp box_10010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt24 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw32,pw120,pw143] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw144 := cornerPower qLo qHi (2074473/4000000:ℚ) (3532193188290,3532193188318) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (3925527/4000000:ℚ) (9706518807538,9706518807543) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1074473/4000000:ℚ) (1245091301229,1245091301249) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (925527/4000000:ℚ) (982845973889,982845973907) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw149 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw150 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private def pw151 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_sharp box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt23 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw149,pw150,pw151] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def box_10011100 : RayRectangle := box_1001110.half true false

private def pw152 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (326741/800000:ℚ) (2418965716725,2418965716751) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (773259/800000:ℚ) (9475410265885,9475410265892) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (226741/800000:ℚ) (1355620242266,1355620242287) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (273259/800000:ℚ) (1822176355687,1822176355711) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw15,pw152,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (3299901/8000000:ℚ) (2457201298360,2457201298386) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (7700099/8000000:ℚ) (9412384121299,9412384121306) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (1299901/8000000:ℚ) (561280242107,561280242121) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (3700099/8000000:ℚ) (2946002281517,2946002281544) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw43,pw152,![pw157,pw158,pw159,pw160]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private theorem check_10011100 : CornerCheck form profiles criticalQ box_10011100 :=
  cornerCheck_sharp box_10011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt29 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw88,pw126,pw121] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_10011101 : RayRectangle := box_1001110.half true true

private def pw162 := cornerPower qLo qHi (4181437/8000000:ℚ) (3576135334197,3576135334225) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (7818563/8000000:ℚ) (9642928443640,9642928443646) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1181437/8000000:ℚ) (482396636001,482396636014) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (2818563/8000000:ℚ) (1913873981497,1913873981521) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw162,pw163,pw164,pw165]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw45.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw166 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private theorem check_10011101 : CornerCheck form profiles criticalQ box_10011101 :=
  cornerCheck_sharp box_10011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw100,pw99,pw166] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_split box_1001110 true check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw167 := cornerPower qLo qHi (4869221/16000000:ℚ) (1517443353683,1517443353706) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (15130779/16000000:ℚ) (9152734795664,9152734795672) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (1869221/16000000:ℚ) (332726143800,332726143810) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (10130779/16000000:ℚ) (4846421402928,4846421402955) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw86,pw15,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (6632293/16000000:ℚ) (2476401967433,2476401967459) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (15367707/16000000:ℚ) (9380929297536,9380929297543) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1632293/16000000:ℚ) (268405875622,268405875632) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (8367707/16000000:ℚ) (3579411512840,3579411512868) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw86,pw152,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw176 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw176.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw176 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_sharp box_100111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt30 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw88,pw87,pw47] (by decide +kernel) (gx:=gap15Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def pw177 := cornerPower qLo qHi (416549/1000000:ℚ) (2495657738512,2495657738538) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (958451/1000000:ℚ) (9349513351511,9349513351518) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (41549/1000000:ℚ) (64635381334,64635381340) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (583451/1000000:ℚ) (4257216439063,4257216439090) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw152,![pw177,pw178,pw179,pw180]⟩

private def gap16Cap : ℚ := 4*(pw175.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw175 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_sharp box_100111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt27 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw88,pw98,pw181] (by decide +kernel) (gx:=gap16Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw182 := cornerPower qLo qHi (1679073/3200000:ℚ) (3598181517815,3598181517843) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (3120927/3200000:ℚ) (9611191142544,9611191142550) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (279073/3200000:ℚ) (209333993490,209333993498) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (1320927/3200000:ℚ) (2460053883498,2460053883524) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw86,pw3,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private theorem check_100111110 : CornerCheck form profiles criticalQ box_100111110 :=
  cornerCheck_sharp box_100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt33 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw100,pw186,pw148] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def box_1001111110 : RayRectangle := box_100111111.half false false

private def pw187 := cornerPower qLo qHi (13297077/32000000:ℚ) (2486022972217,2486022972244) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (30702923/32000000:ℚ) (9365216462673,9365216462680) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (2297077/32000000:ℚ) (153760022776,153760022784) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (17702923/32000000:ℚ) (3912895229358,3912895229385) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw175,pw152,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower qLo qHi (16823221/32000000:ℚ) (3609223352008,3609223352036) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (31176779/32000000:ℚ) (9595336976778,9595336976783) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1823221/32000000:ℚ) (106614005094,106614005100) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (14176779/32000000:ℚ) (2751699407594,2751699407621) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw175,pw3,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw196 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw196.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw197 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private theorem check_1001111110 : CornerCheck form profiles criticalQ box_1001111110 :=
  cornerCheck_sharp box_1001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw100,pw197,pw127] (by decide +kernel) (gx:=gap17Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1001111111 : RayRectangle := box_100111111.half false true

private def pw198 := cornerPower qLo qHi (526741/1000000:ℚ) (3620277667757,3620277667784) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (973259/1000000:ℚ) (9579492473098,9579492473103) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (26741/1000000:ℚ) (32146636943,32146636947) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (473259/1000000:ℚ) (3055230008907,3055230008934) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw198,pw199,pw200,pw201]⟩

private def gap18Cap : ℚ := 4*(pw195.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw195 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw202 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def pw203 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private theorem check_1001111111 : CornerCheck form profiles criticalQ box_1001111111 :=
  cornerCheck_sharp box_1001111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt34 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw100,pw202,pw203] (by decide +kernel) (gx:=gap18Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_100111111 : CornerCheck form profiles criticalQ box_100111111 :=
  cornerCheck_split box_100111111 false check_1001111110 check_1001111111

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_split box_10011111 false check_100111110 check_100111111

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw204 := cornerPower qLo qHi (467509/500000:ℚ) (8989814887730,8989814887739) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (532491/500000:ℚ) (11049343338629,11049343338639) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw204,pw205,pw204,pw204]⟩

private def pw206 := cornerPower qLo qHi (1902527/2000000:ℚ) (9238631276190,9238631276198) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (2097473/2000000:ℚ) (10783393231411,10783393231420) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (902527/2000000:ℚ) (2833249608615,2833249608642) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw206,pw207,pw208,pw208]⟩

private def pw209 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt39 pt20 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw209,pw149,pw52] (by decide +kernel) (gx:=gap1Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw210 := cornerPower qLo qHi (767509/800000:ℚ) (9363977394818,9363977394825) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (832491/800000:ℚ) (10651316858316,10651316858323) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (167509/800000:ℚ) (838934966362,838934966379) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw210,pw211,pw212,pw212]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt40 pt28 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw89,pw109,pw151] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw213 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (2956009/4000000:ℚ) (6191679335842,6191679335865) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (4043991/4000000:ℚ) (10174870056083,10174870056087) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (956009/4000000:ℚ) (1034642854601,1034642854620) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (43991/4000000:ℚ) (7862126748,7862126751) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw15,pw213,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (5944509/8000000:ℚ) (6245698987113,6245698987135) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (8055491/8000000:ℚ) (10110161768837,10110161768840) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (944509/8000000:ℚ) (338328696090,338328696101) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (1055491/8000000:ℚ) (403469577471,403469577482) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw43,pw213,![pw218,pw219,pw220,pw221]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw222 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw223 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_sharp box_1011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt42 pt31 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw222,pw110,pw223,pw70] (by decide +kernel) (gx:=gap11Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half false false

private def pw224 := cornerPower qLo qHi (11921509/16000000:ℚ) (6272773708782,6272773708805) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (16078491/16000000:ℚ) (10077864793817,10077864793821) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (921509/16000000:ℚ) (108454642840,108454642846) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (3078491/16000000:ℚ) (733689361253,733689361268) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw86,pw213,![pw224,pw225,pw226,pw227]⟩

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_sharp box_10111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt43 pt35 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw222,pw110,pw51,pw161] (by decide +kernel) (gx:=gap15Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_10111011 : RayRectangle := box_1011101.half false true

private def box_101110110 : RayRectangle := box_10111011.half true false

private def box_1011101100 : RayRectangle := box_101110110.half false false

private def pw228 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (10158437/16000000:ℚ) (4867409091543,4867409091570) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (15841563/16000000:ℚ) (9843507244099,9843507244103) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (1158437/16000000:ℚ) (155865634589,155865634596) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (4841563/16000000:ℚ) (1503804744523,1503804744545) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw86,pw228,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (4069873/6400000:ℚ) (4879752243505,4879752243531) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (6330127/6400000:ℚ) (9827512635740,9827512635744) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (269873/6400000:ℚ) (66167391043,66167391048) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (2130127/6400000:ℚ) (1748821043664,1748821043688) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw175,pw228,![pw233,pw234,pw235,pw236]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw237 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private theorem check_1011101100 : CornerCheck form profiles criticalQ box_1011101100 :=
  cornerCheck_sharp box_1011101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt45 pt37 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw149,pw237,pw151] (by decide +kernel) (gx:=gap17Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1011101101 : RayRectangle := box_101110110.half false true

private def pw238 := cornerPower qLo qHi (636933/1000000:ℚ) (4892106929183,4892106929210) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (988067/1000000:ℚ) (9811527629164,9811527629169) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (11933/1000000:ℚ) (8947883084,8947883087) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (363067/1000000:ℚ) (2007222613896,2007222613920) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw7,pw228,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_1011101101 : CornerCheck form profiles criticalQ box_1011101101 :=
  cornerCheck_sharp box_1011101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt46 pt38 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw149,pw176,pw242] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_101110110 : CornerCheck form profiles criticalQ box_101110110 :=
  cornerCheck_split box_101110110 false check_1011101100 check_1011101101

private def box_101110111 : RayRectangle := box_10111011.half true true

private def pw243 := cornerPower qLo qHi (5977/8000:ℚ) (6299891629133,6299891629155) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (8023/8000:ℚ) (10045605973777,10045605973780) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (23/8000:ℚ) (937640352,937640355) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (2023/8000:ℚ) (1131431421094,1131431421114) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw7,pw213,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw247.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw247 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110111 : CornerCheck form profiles criticalQ box_101110111 :=
  cornerCheck_sharp box_101110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt44 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw222,pw110,pw202,pw45] (by decide +kernel) (gx:=gap16Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_split box_10111011 true check_101110110 check_101110111

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 false check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw248 := cornerPower qLo qHi (7707581/8000000:ℚ) (9426883968312,9426883968318) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (8292419/8000000:ℚ) (10585504186570,10585504186577) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (707581/8000000:ℚ) (214060771824,214060771832) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw43,pw0,![pw248,pw249,pw250,pw250]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw222.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw222 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw251 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_sharp box_1011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt41 pt43 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw101,pw44,pw251] (by decide +kernel) (gx:=gap11Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def pw252 := cornerPower qLo qHi (967509/1000000:ℚ) (9489945853986,9489945853992) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (1032491/1000000:ℚ) (10519842183363,10519842183369) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (32491/1000000:ℚ) (43772392688,43772392692) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw252,pw253,pw254,pw254]⟩

private def pw255 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_sharp box_1011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt49 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw101,pw98,pw255] (by decide +kernel) (gx:=gap12Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_split box_101111 false check_1011110 check_1011111

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def pw256 := cornerPower qLo qHi (376383/4000000:ℚ) (236127708959,236127708968) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (3623617/4000000:ℚ) (8550215293144,8550215293156) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (623617/4000000:ℚ) (525666286955,525666286969) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (4623617/4000000:ℚ) (12581394766599,12581394766622) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (817151/4000000:ℚ) (806788967596,806788967613) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (3682849/4000000:ℚ) (8772790551865,8772790551876) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (682849/4000000:ℚ) (606971525129,606971525143) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (4182849/4000000:ℚ) (10734148571567,10734148571575) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw260,pw261,pw262,pw263]⟩

private def gap23Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw264 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_sharp box_1100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt24 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw52,pw186,pw264] (by decide +kernel) (gx:=gap23Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_1100001 : RayRectangle := box_110000.half true true

private def pw265 := cornerPower qLo qHi (1257919/4000000:ℚ) (1598465423759,1598465423781) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (3742081/4000000:ℚ) (8997469759767,8997469759776) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (742081/4000000:ℚ) (692512597998,692512598014) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw265,pw266,pw267,pw266]⟩

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_sharp box_1100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt27 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw32,pw87,pw101] (by decide +kernel) (gx:=gap23Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw268 := cornerPower qLo qHi (129041/400000:ℚ) (1664396425685,1664396425708) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (370959/400000:ℚ) (8873965011063,8873965011073) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (170959/400000:ℚ) (2599456342160,2599456342187) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (470959/400000:ℚ) (12954196148375,12954196148400) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_sharp box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt13 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw52,pw90,pw272] (by decide +kernel) (gx:=gap10Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def pw273 := cornerPower qLo qHi (2483347/8000000:ℚ) (1565870037416,1565870037438) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (7516653/8000000:ℚ) (9059458106098,9059458106107) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (516653/8000000:ℚ) (130037117834,130037117841) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (6516653/8000000:ℚ) (7224947497700,7224947497718) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw273,pw274,pw275,pw276]⟩

private def pw277 := cornerPower qLo qHi (3364883/8000000:ℚ) (2534334140862,2534334140889) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (7635117/8000000:ℚ) (9286798229441,9286798229449) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (635117/8000000:ℚ) (180371037213,180371037221) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (5635117/8000000:ℚ) (5738379067281,5738379067306) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw43,pw152,![pw277,pw278,pw279,pw280]⟩

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_sharp box_11001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt34 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw88,pw237,pw17] (by decide +kernel) (gx:=gap8Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def pw281 := cornerPower qLo qHi (267891/640000:ℚ) (2514968499949,2514968499975) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (612109/640000:ℚ) (9318136317390,9318136317397) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (12109/640000:ℚ) (18577872486,18577872490) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (412109/640000:ℚ) (4977440612525,4977440612552) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw86,pw152,![pw281,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (8460347/16000000:ℚ) (3642423703983,3642423704010) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (15539653/16000000:ℚ) (9547832468734,9547832468740) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (539653/16000000:ℚ) (46443683927,46443683932) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (8539653/16000000:ℚ) (3696688085178,3696688085206) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw86,pw3,![pw285,pw286,pw287,pw288]⟩

private def gap24Cap : ℚ := 4*(pw175.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw175 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw289 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def pw290 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private theorem check_110010010 : CornerCheck form profiles criticalQ box_110010010 :=
  cornerCheck_sharp box_110010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt38 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw100,pw289,pw290] (by decide +kernel) (gx:=gap24Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw291 := cornerPower qLo qHi (4246419/8000000:ℚ) (3664619546889,3664619546917) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (7753581/8000000:ℚ) (9516211162985,9516211162991) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (753581/8000000:ℚ) (236533031765,236533031774) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (4753581/8000000:ℚ) (4382167486840,4382167486867) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw291,pw292,pw293,pw294]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw176.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw176 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw295 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private theorem check_110010011 : CornerCheck form profiles criticalQ box_110010011 :=
  cornerCheck_sharp box_110010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt58 pt56 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw100,pw197,pw295] (by decide +kernel) (gx:=gap25Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw296 := cornerPower qLo qHi (427891/800000:ℚ) (3709160336483,3709160336511) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (772109/800000:ℚ) (9453084781960,9453084781966) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (172109/800000:ℚ) (875741780129,875741780146) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (572109/800000:ℚ) (5877757941654,5877757941678) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw296,pw297,pw298,pw299]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_sharp box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt59 pt53 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw100,pw251,pw52] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw300 := cornerPower qLo qHi (1085973/2000000:ℚ) (3798836140677,3798836140705) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1914027/2000000:ℚ) (9327297889802,9327297889809) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (914027/2000000:ℚ) (2890681637004,2890681637031) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw300,pw301,pw302,pw301]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_sharp box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt60 pt54 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw150,pw88,pw166,pw19] (by decide +kernel) (gx:=gap10Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw303 := cornerPower qLo qHi (10589/31250:ℚ) (1799183390506,1799183390529) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (56947/62500:ℚ) (8628851307735,8628851307747) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (51911/31250:ℚ) (22353245694521,22353245694644) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw303,pw304,pw304,pw305]⟩

private def pw306 := cornerPower (2-qHi) (2-qLo) (64/121:ℚ) (7677121042238,7677121042293) (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_sharp box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt54 pt14 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw52,pw71,pw306] (by decide +kernel) (gx:=gap7Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw307 := cornerPower qLo qHi (8738/15625:ℚ) (3980547473766,3980547473794) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (29399/31250:ℚ) (9077595254801,9077595254810) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (22512/15625:ℚ) (17838799676310,17838799676382) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw307,pw308,pw308,pw309]⟩

private def pw310 := cornerPower (2-qHi) (2-qLo) (64/107:ℚ) (8079082658196,8079082658243) (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_sharp box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw88,pw32,pw310] (by decide +kernel) (gx:=gap7Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half false false

private def box_111000000 : RayRectangle := box_11100000.half true false

private def pw311 := cornerPower qLo qHi (10223419/16000000:ℚ) (4916850871168,4916850871195) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (15776581/16000000:ℚ) (9779586437749,9779586437754) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (776581/16000000:ℚ) (82692308254,82692308259) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (6776581/16000000:ℚ) (2562333610768,2562333610795) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw86,pw228,![pw311,pw312,pw313,pw314]⟩

private theorem check_111000000 : CornerCheck form profiles criticalQ box_111000000 :=
  cornerCheck_sharp box_111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt47 pt58 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw149,pw176,pw150] (by decide +kernel) (gx:=gap24Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_111000001 : RayRectangle := box_11100000.half true true

private def pw315 := cornerPower qLo qHi (11986491/16000000:ℚ) (6327052699395,6327052699417) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (16013509/16000000:ℚ) (10013385340761,10013385340764) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (1013509/16000000:ℚ) (126110580210,126110580217) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (5013509/16000000:ℚ) (1589327791118,1589327791140) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw86,pw213,![pw315,pw316,pw317,pw318]⟩

private theorem check_111000001 : CornerCheck form profiles criticalQ box_111000001 :=
  cornerCheck_sharp box_111000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw222,pw110,pw202,pw90] (by decide +kernel) (gx:=gap24Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_split box_11100000 true check_111000000 check_111000001

private def box_11100001 : RayRectangle := box_1110000.half false true

private def pw319 := cornerPower qLo qHi (6009491/8000000:ℚ) (6354256870985,6354256871008) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (7990509/8000000:ℚ) (9981202926909,9981202926912) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (990509/8000000:ℚ) (364814420014,364814420025) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (2990509/8000000:ℚ) (2102201787661,2102201787686) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw43,pw213,![pw319,pw320,pw321,pw322]⟩

private def pw323 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_sharp box_11100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt65 pt59 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw323,pw110,pw98,pw53] (by decide +kernel) (gx:=gap25Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 false check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw324 := cornerPower qLo qHi (3020991/4000000:ℚ) (6408794324748,6408794324770) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (3979009/4000000:ℚ) (9916952885709,9916952885712) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (979009/4000000:ℚ) (1074372121941,1074372121960) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (1979009/4000000:ℚ) (3278053884969,3278053884997) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw15,pw213,![pw324,pw325,pw326,pw327]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_sharp box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt66 pt60 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw323,pw149,pw44,pw295] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw328 := cornerPower qLo qHi (7772563/8000000:ℚ) (9553162780918,9553162780924) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (8227437/8000000:ℚ) (10454331094389,10454331094395) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (1227437/8000000:ℚ) (512503277615,512503277628) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw43,pw0,![pw328,pw329,pw330,pw330]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_sharp box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw101,pw51,pw45] (by decide +kernel) (gx:=gap8Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw331 := cornerPower qLo qHi (3902527/4000000:ℚ) (9616534479788,9616534479794) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (4097473/4000000:ℚ) (10388971166718,10388971166724) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (1097473/4000000:ℚ) (1287597780576,1287597780597) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw331,pw332,pw333,pw333]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_sharp box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt67 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw111,pw223,pw16] (by decide +kernel) (gx:=gap9Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw334 := cornerPower qLo qHi (2580223/4000000:ℚ) (4991358715866,4991358715893) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (3919777/4000000:ℚ) (9683993733325,9683993733330) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (919777/4000000:ℚ) (973185628486,973185628504) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (2419777/4000000:ℚ) (4508447535621,4508447535648) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw228,![pw334,pw335,pw336,pw337]⟩

private def pw338 := cornerPower qLo qHi (1306357/2000000:ℚ) (5091344307848,5091344307874) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (1943643/2000000:ℚ) (9557076725616,9557076725622) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (943643/2000000:ℚ) (3040534463315,3040534463342) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (1693643/2000000:ℚ) (7683389166467,7683389166484) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw228,![pw338,pw339,pw340,pw341]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_sharp box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt70 pt61 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw290,pw100,pw242,pw88] (by decide +kernel) (gx:=gap10Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw342 := cornerPower qLo qHi (1526741/2000000:ℚ) (6518384331062,6518384331084) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (1973259/2000000:ℚ) (9788912857665,9788912857670) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (973259/2000000:ℚ) (3193164157697,3193164157725) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (1473259/2000000:ℚ) (6160200007513,6160200007536) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw213,![pw342,pw343,pw344,pw345]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_sharp box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt67 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw323,pw149,pw16,pw61] (by decide +kernel) (gx:=gap10Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def pw346 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (3461759/4000000:ℚ) (7952849113539,7952849113555) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (4038241/4000000:ℚ) (10151949516097,10151949516101) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (1038241/4000000:ℚ) (1179205475039,1179205475059) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (1538241/4000000:ℚ) (2198791877536,2198791877562) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw15,pw346,![pw347,pw348,pw349,pw350]⟩

private def pw351 := cornerPower qLo qHi (6074473/8000000:ℚ) (6463503605456,6463503605478) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (7925527/8000000:ℚ) (9852856109140,9852856109144) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (2925527/8000000:ℚ) (2030262854335,2030262854359) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (4925527/8000000:ℚ) (4636046734546,4636046734573) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw152,pw213,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (6956009/8000000:ℚ) (8012083417772,8012083417787) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (8043991/8000000:ℚ) (10087295173393,10087295173396) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (3043991/8000000:ℚ) (2162100310139,2162100310164) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (4043991/8000000:ℚ) (3391623352026,3391623352053) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw152,pw346,![pw355,pw356,pw357,pw358]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw222.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw222 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101100 : CornerCheck form profiles criticalQ box_11101100 :=
  cornerCheck_sharp box_11101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw110,pw31,pw247] (by decide +kernel) (gx:=gap13Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11101101 : RayRectangle := box_1110110.half false true

private def pw359 := cornerPower qLo qHi (13977/16000:ℚ) (8071479790585,8071479790600) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (16023/16000:ℚ) (10022793413319,10022793413322) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (8023/16000:ℚ) (3348535324590,3348535324618) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (10023/16000:ℚ) (4764955477348,4764955477375) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw346,![pw359,pw360,pw361,pw362]⟩

private theorem check_11101101 : CornerCheck form profiles criticalQ box_11101101 :=
  cornerCheck_sharp box_11101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt75 pt72 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw110,pw109,pw222] (by decide +kernel) (gx:=gap14Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw363 := cornerPower qLo qHi (1967509/2000000:ℚ) (9743741123994,9743741123999) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (2032491/2000000:ℚ) (10258705790491,10258705790496) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (1032491/2000000:ℚ) (3506614061120,3506614061148) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw363,pw364,pw365,pw365]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw34.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_sharp box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt69 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw111,pw148,pw47] (by decide +kernel) (gx:=gap10Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw366 := cornerPower qLo qHi (2204437/4000000:ℚ) (3889300134008,3889300134036) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (3795563/4000000:ℚ) (9202133978127,9202133978135) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (2795563/4000000:ℚ) (5667539598393,5667539598418) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (4795563/4000000:ℚ) (13330999948970,13330999948999) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw213,pw3,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (3085973/4000000:ℚ) (6628658603147,6628658603168) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (3914027/4000000:ℚ) (9661487979442,9661487979447) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (2914027/4000000:ℚ) (6052884447341,6052884447365) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw213,pw213,![pw370,pw371,pw372,pw371]⟩

private def pw373 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw374 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def pw375 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_sharp box_111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt72 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw373,pw149,pw374,pw375] (by decide +kernel) (gx:=gap19Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_111101 : RayRectangle := box_11110.half false true

private def pw376 := cornerPower qLo qHi (24363/31250:ℚ) (6739614141582,6739614141603) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (60649/62500:ℚ) (9534680365323,9534680365329) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (38137/31250:ℚ) (13711776227908,13711776227940) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw213,![pw376,pw377,pw377,pw378]⟩

private def pw379 := cornerPower (2-qHi) (2-qLo) (64/93:ℚ) (8563241246963,8563241247000) (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_sharp box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt79 pt63 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw373,pw100,pw100,pw379] (by decide +kernel) (gx:=gap22Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw380 := cornerPower qLo qHi (1227891/1600000:ℚ) (6573436122400,6573436122421) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (1572109/1600000:ℚ) (9725123393263,9725123393268) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (972109/1600000:ℚ) (4539480557585,4539480557612) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (1372109/1600000:ℚ) (7838505753523,7838505753539) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw228,pw213,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (7020991/8000000:ℚ) (8131037918825,8131037918839) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (7979009/8000000:ℚ) (9958444492400,9958444492404) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (4979009/8000000:ℚ) (4716084825500,4716084825527) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (5979009/8000000:ℚ) (6303248166159,6303248166182) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw228,pw346,![pw384,pw385,pw386,pw387]⟩

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_sharp box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt76 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw110,pw247,pw61] (by decide +kernel) (gx:=gap20Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw388 := cornerPower qLo qHi (3526741/4000000:ℚ) (8190757491389,8190757491403) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (3973259/4000000:ℚ) (9894248668638,9894248668641) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (2973259/4000000:ℚ) (6249044840551,6249044840574) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (3473259/4000000:ℚ) (7994763616267,7994763616282) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw213,pw346,![pw388,pw389,pw390,pw391]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_sharp box_11111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt82 pt79 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw149,pw222,pw100] (by decide +kernel) (gx:=gap21Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw392 := cornerPower qLo qHi (7902527/8000000:ℚ) (9807575538570,9807575538574) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (8097473/8000000:ℚ) (10193800843048,10193800843052) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (5097473/8000000:ℚ) (4895164392166,4895164392193) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw228,pw0,![pw392,pw393,pw394,pw394]⟩

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_sharp box_11111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt77 pt82 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw111,pw47,pw222] (by decide +kernel) (gx:=gap20Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def pw395 := cornerPower qLo qHi (3967509/4000000:ℚ) (9871563663533,9871563663537) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (4032491/4000000:ℚ) (10129048059159,10129048059163) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (3032491/4000000:ℚ) (6447504643704,6447504643726) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw213,pw0,![pw395,pw396,pw397,pw397]⟩

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_sharp box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt84 pt83 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw110,pw323,pw34] (by decide +kernel) (gx:=gap21Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw398 := cornerPower qLo qHi (55613/62500:ℚ) (8310679735218,8310679735231) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (123149/125000:ℚ) (9766317352054,9766317352059) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (69387/62500:ℚ) (11801963734743,11801963734760) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw0,pw346,![pw398,pw399,pw399,pw400]⟩

private def pw401 := cornerPower (2-qHi) (2-qLo) (64/79:ℚ) (9163175764539,9163175764562) (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_sharp box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt83 pt80 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw149,pw149,pw401] (by decide +kernel) (gx:=gap22Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw402 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (29977/32000:ℚ) (9016699456341,9016699456350) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (32023/32000:ℚ) (10011394312554,10011394312557) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (24023/32000:ℚ) (6347988500024,6347988500046) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (26023/32000:ℚ) (7205797775431,7205797775450) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw213,pw402,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower qLo qHi (7085973/8000000:ℚ) (8250638199208,8250638199222) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (7914027/8000000:ℚ) (9830206201523,9830206201527) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (6914027/8000000:ℚ) (7935576713555,7935576713570) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw346,pw346,![pw407,pw408,pw409,pw408]⟩

private def pw410 := cornerPower qLo qHi (7526741/8000000:ℚ) (9078736559721,9078736559730) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (7973259/8000000:ℚ) (9947072466726,9947072466729) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (6973259/8000000:ℚ) (8043597756340,8043597756354) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (7473259/8000000:ℚ) (8976703556791,8976703556800) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw346,pw402,![pw410,pw411,pw412,pw413]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw34.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_sharp box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw110,pw34,pw149] (by decide +kernel) (gx:=gap26Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw414 := cornerPower qLo qHi (7967509/8000000:ℚ) (9935705237351,9935705237354) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (8032491/8000000:ℚ) (10064447692950,10064447692953) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (7032491/8000000:ℚ) (8152156870759,8152156870773) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw346,pw0,![pw414,pw415,pw416,pw416]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw52.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_sharp box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt85 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw110,pw18,pw52] (by decide +kernel) (gx:=gap26Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def pw417 := cornerPower qLo qHi (118113/125000:ℚ) (9140930513288,9140930513297) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (248149/250000:ℚ) (9882903763868,9882903763872) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (131887/125000:ℚ) (10887217757959,10887217757968) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw0,pw402,![pw417,pw418,pw418,pw419]⟩

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt89 pt86 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw149,pw149,pw33] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def box_11111111100 : RayRectangle := box_1111111110.half false false

private def pw420 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (61977/64000:ℚ) (9503655534261,9503655534267) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (64023/64000:ℚ) (10005696557660,10005696557664) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (56023/64000:ℚ) (8097810172976,8097810172990) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (58023/64000:ℚ) (8560765930746,8560765930758) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw346,pw420,![pw421,pw422,pw423,pw424]⟩

private def pw425 := cornerPower qLo qHi (15085973/16000000:ℚ) (9109813947781,9109813947790) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (15914027/16000000:ℚ) (9914968956226,9914968956230) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (14914027/16000000:ℚ) (8945794722380,8945794722390) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw402,pw402,![pw425,pw426,pw427,pw426]⟩

private def pw428 := cornerPower qLo qHi (15526741/16000000:ℚ) (9535261451756,9535261451762) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (15973259/16000000:ℚ) (9973523275484,9973523275487) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (14973259/16000000:ℚ) (9002171896395,9002171896404) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (15473259/16000000:ℚ) (9483256946766,9483256946772) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw402,pw420,![pw428,pw429,pw430,pw431]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw52.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111100 : CornerCheck form profiles criticalQ box_11111111100 :=
  cornerCheck_sharp box_11111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw110,pw52,pw149] (by decide +kernel) (gx:=gap28Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11111111101 : RayRectangle := box_1111111110.half false true

private def pw432 := cornerPower qLo qHi (243113/250000:ℚ) (9566906081219,9566906081225) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (498149/500000:ℚ) (9941388252411,9941388252414) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (256887/250000:ℚ) (10440130201794,10440130201800) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw0,pw420,![pw432,pw433,pw433,pw434]⟩

private theorem check_11111111101 : CornerCheck form profiles criticalQ box_11111111101 :=
  cornerCheck_sharp box_11111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt94 pt91 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw149,pw149,pw89] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_split box_1111111110 false check_11111111100 check_11111111101

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def pw435 := cornerPower qLo qHi (15967509/16000000:ℚ) (9967833486264,9967833486267) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (16032491/16000000:ℚ) (10032204746286,10032204746289) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (15032491/16000000:ℚ) (9058679679911,9058679679920) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw402,pw0,![pw435,pw436,pw437,pw437]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw88.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt90 pt94 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw110,pw32,pw88] (by decide +kernel) (gx:=gap28Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def pw438 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (125977/128000:ℚ) (9750662123343,9750662123348) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (128023/128000:ℚ) (10002848129164,10002848129167) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (120023/128000:ℚ) (9030409475358,9030409475368) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (122023/128000:ℚ) (9270071171257,9270071171264) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw402,pw438,![pw439,pw440,pw441,pw442]⟩

private def pw443 := cornerPower qLo qHi (493113/500000:ℚ) (9782568452034,9782568452038) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (998149/1000000:ℚ) (9970678231082,9970678231085) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (506887/500000:ℚ) (10219190569705,10219190569710) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw0,pw438,![pw443,pw444,pw444,pw445]⟩

private def pw446 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw88.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt97 pt95 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw110,pw149,pw111] (by decide +kernel) (gx:=gap29Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private def box_1111111111110 : RayRectangle := box_111111111111.half false false

private def pw447 := cornerPower qLo qHi (31526741/32000000:ℚ) (9766610478975,9766610478979) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (31973259/32000000:ℚ) (9986758399396,9986758399400) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (30973259/32000000:ℚ) (9496248231357,9496248231364) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (31473259/32000000:ℚ) (9740363710922,9740363710927) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw420,pw438,![pw447,pw448,pw449,pw450]⟩

private def pw451 := cornerPower qLo qHi (31967509/32000000:ℚ) (9983911962047,9983911962050) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (32032491/32000000:ℚ) (10016097596086,10016097596089) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (31032491/32000000:ℚ) (9525047623707,9525047623713) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw420,pw0,![pw451,pw452,pw453,pw453]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw100.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt96 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw110,pw100,pw100] (by decide +kernel) (gx:=gap30Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half false true

private def box_11111111111110 : RayRectangle := box_1111111111111.half true false

private def pw454 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (253977/256000:ℚ) (9875040619115,9875040619119) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (256023/256000:ℚ) (10001424027164,10001424027167) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (248023/256000:ℚ) (9510643904293,9510643904299) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (250023/256000:ℚ) (9632483624598,9632483624604) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw420,pw454,![pw455,pw456,pw457,pw458]⟩

private def pw459 := cornerPower qLo qHi (993113/1000000:ℚ) (9891063718257,9891063718261) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (1998149/2000000:ℚ) (9985335143288,9985335143292) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (1006887/1000000:ℚ) (10109376034113,10109376034116) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw0,pw454,![pw459,pw460,pw460,pw461]⟩

private def pw462 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw100.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt101 pt98 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw110,pw149,pw110] (by decide +kernel) (gx:=gap31Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half true true

private def box_111111111111110 : RayRectangle := box_11111111111111.half false false

private def pw463 := cornerPower qLo qHi (63526741/64000000:ℚ) (9883050970233,9883050970237) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (63973259/64000000:ℚ) (9993378390252,9993378390255) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (62973259/64000000:ℚ) (9746922958955,9746922958960) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (63473259/64000000:ℚ) (9869866759795,9869866759799) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw438,pw454,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower qLo qHi (63967509/64000000:ℚ) (9991954786004,9991954786007) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (64032491/64000000:ℚ) (10008047603527,10008047603530) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (63032491/64000000:ℚ) (9761457663129,9761457663133) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw438,pw0,![pw467,pw468,pw469,pw469]⟩

private def pw470 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw470.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw470 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt100 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw110,pw149,pw149] (by decide +kernel) (gx:=gap32Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half false true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half true false

private def pw471 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (509977/512000:ℚ) (9937447818772,9937447818775) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (512023/512000:ℚ) (10000712004227,10000712004230) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (504023/512000:ℚ) (9754189311870,9754189311874) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (506023/512000:ℚ) (9815606973961,9815606973965) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw438,pw471,![pw472,pw473,pw474,pw475]⟩

private def pw476 := cornerPower qLo qHi (1993113/2000000:ℚ) (9945476811424,9945476811427) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (3998149/4000000:ℚ) (9992666578771,9992666578774) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (2006887/2000000:ℚ) (10054633126475,10054633126478) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw0,pw471,![pw476,pw477,pw477,pw478]⟩

private def pw479 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw470.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw470 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt105 pt102 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw110,pw149,pw110] (by decide +kernel) (gx:=gap33Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half true true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half false false

private def pw480 := cornerPower qLo qHi (127526741/128000000:ℚ) (9941462015947,9941462015950) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (127973259/128000000:ℚ) (9996688992781,9996688992784) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (126973259/128000000:ℚ) (9873162203429,9873162203433) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (127473259/128000000:ℚ) (9934854741441,9934854741445) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw454,pw471,![pw480,pw481,pw482,pw483]⟩

private def pw484 := cornerPower qLo qHi (127967509/128000000:ℚ) (9995977094278,9995977094281) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (128032491/128000000:ℚ) (10004023503102,10004023503106) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (127032491/128000000:ℚ) (9880463141106,9880463141110) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw454,pw0,![pw484,pw485,pw486,pw486]⟩

private def pw487 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw487.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw487 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt104 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw110,pw149,pw149] (by decide +kernel) (gx:=gap34Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half false true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half true false

private def pw488 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (1021977/1024000:ℚ) (9968705801597,9968705801600) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (1024023/1024000:ℚ) (10000355999774,10000355999777) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (1016023/1024000:ℚ) (9876812423290,9876812423294) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (1018023/1024000:ℚ) (9907645165613,9907645165616) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw454,pw488,![pw489,pw490,pw491,pw492]⟩

private def pw493 := cornerPower qLo qHi (3993113/4000000:ℚ) (9972724653647,9972724653651) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (7998149/8000000:ℚ) (9996333041191,9996333041194) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (4006887/4000000:ℚ) (10027302830813,10027302830816) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw0,pw488,![pw493,pw494,pw494,pw495]⟩

private def pw496 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw487.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw487 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt109 pt106 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw110,pw149,pw110] (by decide +kernel) (gx:=gap35Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half true true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half false false

private def pw497 := cornerPower qLo qHi (255526741/256000000:ℚ) (9970715152892,9970715152895) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (255973259/256000000:ℚ) (9998344445806,9998344445809) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (254973259/256000000:ℚ) (9936506408074,9936506408077) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (255473259/256000000:ℚ) (9967407727952,9967407727955) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw471,pw488,![pw497,pw498,pw499,pw500]⟩

private def pw501 := cornerPower qLo qHi (255967509/256000000:ℚ) (9997988472461,9997988472464) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (256032491/256000000:ℚ) (10002011676881,10002011676884) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (255032491/256000000:ℚ) (9940165252779,9940165252783) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw471,pw0,![pw501,pw502,pw503,pw503]⟩

private def pw504 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw504.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw504 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_sharp box_1111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt108 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw110,pw149,pw149] (by decide +kernel) (gx:=gap36Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half false true

private theorem check_1111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111 :=
  cornerCheck_split box_111111111111111111 false check_1111111111111111110 check_1111111111111111111

private theorem check_11111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111 :=
  cornerCheck_split box_11111111111111111 true check_111111111111111110 check_111111111111111111

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_split box_1111111111111111 false check_11111111111111110 check_11111111111111111

private theorem check_111111111111111 : CornerCheck form profiles criticalQ box_111111111111111 :=
  cornerCheck_split box_111111111111111 true check_1111111111111110 check_1111111111111111

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_split box_11111111111111 false check_111111111111110 check_111111111111111

private theorem check_1111111111111 : CornerCheck form profiles criticalQ box_1111111111111 :=
  cornerCheck_split box_1111111111111 true check_11111111111110 check_11111111111111

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_split box_111111111111 false check_1111111111110 check_1111111111111

private theorem check_11111111111 : CornerCheck form profiles criticalQ box_11111111111 :=
  cornerCheck_split box_11111111111 true check_111111111110 check_111111111111

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_split box_1111111111 false check_11111111110 check_11111111111

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 true check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 true check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (17/50:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (9/25:ℚ), (7/50:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (33/100:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (7/20:ℚ), (7/50:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(10592509/50000000:ℚ), (16289027/50000000:ℚ), (180613/390625:ℚ)], ![(10592509/50000000:ℚ), (15289027/50000000:ℚ), (376851/781250:ℚ)], ![(8467509/50000000:ℚ), (18414027/50000000:ℚ), (180613/390625:ℚ)], ![(7467509/50000000:ℚ), (18414027/50000000:ℚ), (376851/781250:ℚ)], ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)], ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)], ![(17/100:ℚ), (9/25:ℚ), (47/100:ℚ)], ![(3/20:ℚ), (9/25:ℚ), (49/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) (cornerShift 1 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfThinBandBox011Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox100Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(851563/1000000:ℚ), (139961/250000:ℚ), (-411407/1000000:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (43/160:ℚ), (137/800:ℚ), (7/100:ℚ)] ![(23976563/100000000:ℚ), (8358711/25000000:ℚ), (42588593/100000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (247/800:ℚ), (137/800:ℚ), (3/100:ℚ)] ![(19976563/100000000:ℚ), (8358711/25000000:ℚ), (46588593/100000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)] ![(18101563/100000000:ℚ), (9827461/25000000:ℚ), (42588593/100000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (131/400:ℚ), (61/400:ℚ), (3/100:ℚ)] ![(18101563/100000000:ℚ), (8827461/25000000:ℚ), (46588593/100000000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (207/800:ℚ), (137/800:ℚ), (7/100:ℚ)] ![(193/800:ℚ), (263/800:ℚ), (43/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (239/800:ℚ), (137/800:ℚ), (3/100:ℚ)] ![(161/800:ℚ), (263/800:ℚ), (47/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)] ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (131/400:ℚ), (57/400:ℚ), (3/100:ℚ)] ![(69/400:ℚ), (143/400:ℚ), (47/100:ℚ)]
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

private def diagRadius : ℚ := (1/64:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (851563/1000000:ℚ) (7751686821800,7751686821816) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1148437/1000000:ℚ) (12452817402328,12452817402349) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (398969/800000:ℚ) (3319726133317,3319726133344) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (801031/800000:ℚ) (10020433902210,10020433902213) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (798969/800000:ℚ) (9979581496499,9979581496503) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (185381/250000:ℚ) (6225200318856,6225200318879) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (189619/250000:ℚ) (6452266896827,6452266896849) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (310381/250000:ℚ) (14090141058719,14090141058754) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1554689/4000000:ℚ) (2236172449141,2236172449167) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2445311/4000000:ℚ) (4584083071326,4584083071353) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3554689/4000000:ℚ) (8293873138215,8293873138229) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_sharp box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half false true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (126297/200000:ℚ) (4825950944674,4825950944701) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (73703/200000:ℚ) (2055169765106,2055169765130) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (326297/200000:ℚ) (21723821135100,21723821135217) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw20,pw21,pw20,pw22]⟩

private def pw23 := cornerPower qLo qHi (1114533/4000000:ℚ) (1319465446903,1319465446924) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (885467/4000000:ℚ) (916278918168,916278918186) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (3114533/4000000:ℚ) (6726153797670,6726153797691) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (5114533/4000000:ℚ) (14763468346553,14763468346594) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (64/105:ℚ) (8142599372157,8142599372203) (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_sharp box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw31 := cornerPower qLo qHi (2578283/8000000:ℚ) (1661803956419,1661803956442) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (7421717/8000000:ℚ) (8878775006832,8878775006842) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (8578283/8000000:ℚ) (11169682280741,11169682280752) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (1697971/8000000:ℚ) (857170249648,857170249665) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (4302029/8000000:ℚ) (3740974151054,3740974151082) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (7697971/8000000:ℚ) (9408261638598,9408261638605) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5697971/8000000:ℚ) (5840156277965,5840156277989) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_sharp box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw40,pw41,pw29] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw42 := cornerPower qLo qHi (291719/2000000:ℚ) (473007344096,473007344109) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (1708281/2000000:ℚ) (7788907239389,7788907239405) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (2291719/2000000:ℚ) (12408549102519,12408549102540) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw42,pw43,pw44,pw42]⟩

private def pw45 := cornerPower qLo qHi (71641/2000000:ℚ) (51091996552,51091996556) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (928359/2000000:ℚ) (2962850510739,2962850510766) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (2071641/2000000:ℚ) (10573660511163,10573660511170) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (1071641/2000000:ℚ) (3719681820610,3719681820638) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw45,pw46,pw47,pw48]⟩

private def gap3Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_sharp box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw50,pw16,pw51] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw52 := cornerPower qLo qHi (817659/8000000:ℚ) (269194687695,269194687704) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (1182341/8000000:ℚ) (482981800941,482981800954) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (6817659/8000000:ℚ) (7760985756680,7760985756696) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (8817659/8000000:ℚ) (11667713745678,11667713745693) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_sharp box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt7 pt5 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw58,pw59] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw60 := cornerPower qLo qHi (251563/1600000:ℚ) (532751989317,532751989331) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (548437/1600000:ℚ) (1832327744830,1832327744854) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (1451563/1600000:ℚ) (8570009397217,8570009397229) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw60,pw61,pw62,pw62]⟩

private def pw63 := cornerPower qLo qHi (19199/1000000:ℚ) (19013451903,19013451906) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (269199/1000000:ℚ) (1249360519379,1249360519400) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (980801/1000000:ℚ) (9697416352296,9697416352301) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (730801/1000000:ℚ) (6083124894175,6083124894199) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_sharp box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw69,pw70] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw71 := cornerPower qLo qHi (1104223/16000000:ℚ) (144463581273,144463581280) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (4895777/16000000:ℚ) (1530581265558,1530581265581) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (15104223/16000000:ℚ) (9127287115783,9127287115791) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (13104223/16000000:ℚ) (7287355393804,7287355393823) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (223911/16000000:ℚ) (11518844317,11518844320) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (1776089/16000000:ℚ) (306836637435,306836637446) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (14223911/16000000:ℚ) (8298639527341,8298639527355) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (16223911/16000000:ℚ) (10222712716369,10222712716374) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw19,pw38,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw80.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_sharp box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw82,pw83,pw84] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw85 := cornerPower qLo qHi (664067/16000000:ℚ) (64524924940,64524924945) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (3335933/16000000:ℚ) (833287394883,833287394900) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (14664067/16000000:ℚ) (8709325636595,8709325636606) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw85,pw86,pw87,pw87]⟩

private def pw88 := cornerPower qLo qHi (37367/800000:ℚ) (77811917020,77811917025) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (137367/800000:ℚ) (612596753639,612596753653) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (762633/800000:ℚ) (9269864067957,9269864067965) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (662633/800000:ℚ) (7418621940641,7418621940659) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw38,pw19,![pw88,pw89,pw90,pw91]⟩

private def gap5Cap : ℚ := 4*(pw79.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw79 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_sharp box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw93,pw94,pw70] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def pw95 := cornerPower qLo qHi (148437/2000000:ℚ) (162107888414,162107888421) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1851563/2000000:ℚ) (8849469263919,8849469263929) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw95,pw95,pw96,pw96]⟩

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_sharp box_00111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw67,pw58,pw40] (by decide +kernel) (gx:=gap5Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw97 := cornerPower qLo qHi (411407/1000000:ℚ) (2447006214691,2447006214717) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (2411407/1000000:ℚ) (40353799793758,40353799794139) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw97,pw97,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (234221/4000000:ℚ) (111336629829,111336629835) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (2234221/4000000:ℚ) (3972915369749,3972915369776) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (8234221/4000000:ℚ) (31403991265251,31403991265495) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw99,pw100,pw100,pw101]⟩

private def gap6Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (64/155:ℚ) (6927278196184,6927278196252) (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_sharp box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw103,pw104,pw105] (by decide +kernel) (gx:=gap6Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw106 := cornerPower qLo qHi (674377/4000000:ℚ) (595079192966,595079192981) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (2674377/4000000:ℚ) (5283106145096,5283106145121) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (6674377/4000000:ℚ) (22512181894565,22512181894691) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw106,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (62653/8000000:ℚ) (4590227549,4590227552) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1937347/8000000:ℚ) (1056450657800,1056450657819) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (5937347/8000000:ℚ) (6233776543482,6233776543505) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (11937347/8000000:ℚ) (18857961493006,18857961493089) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw109,pw110,pw111,pw112]⟩

private def gap7Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (64/107:ℚ) (8079082658196,8079082658243) (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_sharp box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt10 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw39,pw15,pw114] (by decide +kernel) (gx:=gap7Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw115 := cornerPower qLo qHi (377503/8000000:ℚ) (79080780424,79080780429) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (6377503/8000000:ℚ) (6981960322782,6981960322802) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (10377503/8000000:ℚ) (15104464341267,15104464341312) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw115,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (656401/16000000:ℚ) (63348315795,63348315801) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (1343599/16000000:ℚ) (197159451430,197159451439) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (13343599/16000000:ℚ) (7499468078242,7499468078259) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (19343599/16000000:ℚ) (13509159412527,13509159412557) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw118,pw119,pw120,pw121]⟩

private def gap8Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw124 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_sharp box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw123,pw29,pw124] (by decide +kernel) (gx:=gap8Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def pw125 := cornerPower qLo qHi (64619/500000:ℚ) (390469246595,390469246607) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (60381/500000:ℚ) (350666232719,350666232730) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (435381/500000:ℚ) (8030505998197,8030505998212) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (560381/500000:ℚ) (11980553377002,11980553377019) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_sharp box_0110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt17 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw80,pw50,pw130] (by decide +kernel) (gx:=gap8Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw131 := cornerPower qLo qHi (73703/400000:ℚ) (685056588367,685056588383) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (126297/400000:ℚ) (1608650314890,1608650314913) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (326297/400000:ℚ) (7241273711734,7241273711753) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (526297/400000:ℚ) (15448325538317,15448325538365) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw131,pw132,pw133,pw134]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw135 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw136 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw137 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_sharp box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw49,pw136,pw137] (by decide +kernel) (gx:=gap9Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw138 := cornerPower qLo qHi (588593/2000000:ℚ) (1438945346997,1438945347019) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1411407/2000000:ℚ) (5755353142790,5755353142815) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (3411407/2000000:ℚ) (23310866416173,23310866416309) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw138,pw139,pw139,pw140]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def pw142 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw143 := cornerPower (2-qHi) (2-qLo) (16/33:ℚ) (7404823619097,7404823619157) (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_sharp box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt25 pt19 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw51,pw142,pw143] (by decide +kernel) (gx:=gap10Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw144 := cornerPower qLo qHi (827969/4000000:ℚ) (823783096908,823783096925) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (2827969/4000000:ℚ) (5772020595171,5772020595195) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (5172031/4000000:ℚ) (15027391564371,15027391564415) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw144,pw145,pw146,pw144]⟩

private def pw147 := cornerPower qLo qHi (2029/6400:ℚ) (1619069509187,1619069509210) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (7571/6400:ℚ) (13051484140872,13051484140898) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (1171/6400:ℚ) (677477818252,677477818268) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw147,pw147,pw148,pw149]⟩

private def pw150 := cornerPower (2-qHi) (2-qLo) (64/83:ℚ) (8977244369436,8977244369464) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt27 pt9 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw15,pw150,pw68] (by decide +kernel) (gx:=gap0Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw151 := cornerPower qLo qHi (1124843/8000000:ℚ) (446287781951,446287781963) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3124843/8000000:ℚ) (2253825979310,2253825979335) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (8875157/8000000:ℚ) (11788531553649,11788531553665) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2875157/8000000:ℚ) (1975138781171,1975138781195) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (1564999/8000000:ℚ) (753240622725,753240622741) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (8435001/8000000:ℚ) (10875430383352,10875430383361) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (4435001/8000000:ℚ) (3925893619724,3925893619752) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw155,pw155,pw156,pw157]⟩

private def pw158 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def pw159 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw160 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw161 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_sharp box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt29 pt12 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw159,pw160,pw161] (by decide +kernel) (gx:=gap2Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw162 := cornerPower qLo qHi (1718591/16000000:ℚ) (291242417505,291242417515) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (3718591/16000000:ℚ) (989790721416,989790721435) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (16281409/16000000:ℚ) (10280194740245,10280194740250) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (10281409/16000000:ℚ) (4961128292954,4961128292980) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (2158747/16000000:ℚ) (418034589207,418034589219) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (15841253/16000000:ℚ) (9843201941827,9843201941831) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (11841253/16000000:ℚ) (6205974991076,6205974991099) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw166,pw166,pw167,pw168]⟩

private def gap11Cap : ℚ := 4*(pw79.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw79 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw170 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_sharp box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt31 pt16 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw113,pw169,pw170] (by decide +kernel) (gx:=gap4Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def pw171 := cornerPower qLo qHi (2906087/32000000:ℚ) (223213523089,223213523098) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (4906087/32000000:ℚ) (511897711690,511897711703) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (31093913/32000000:ℚ) (9554945802554,9554945802560) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (25093913/32000000:ℚ) (6802321253594,6802321253614) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw38,pw79,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (3786399/32000000:ℚ) (339516472869,339516472879) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (1786399/32000000:ℚ) (103221495631,103221495637) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (30213601/32000000:ℚ) (9129755897337,9129755897346) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (28213601/32000000:ℚ) (8190607029751,8190607029765) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw19,pw79,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap12Cap : ℚ := 4*(pw179.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw179 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_sharp box_100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt33 pt17 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw81,pw94,pw50] (by decide +kernel) (gx:=gap5Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_100101011 : RayRectangle := box_10010101.half true true

private def pw180 := cornerPower qLo qHi (2598903/16000000:ℚ) (560972650674,560972650688) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (598903/16000000:ℚ) (54781429955,54781429960) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (15401097/16000000:ℚ) (9413255003543,9413255003550) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (13401097/16000000:ℚ) (7550751368960,7550751368977) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw19,pw38,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw184.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_sharp box_100101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt32 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw123,pw17,pw29] (by decide +kernel) (gx:=gap5Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw185 := cornerPower qLo qHi (1785077/8000000:ℚ) (927904052553,927904052571) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (785077/8000000:ℚ) (252392298975,252392298984) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (8214923/8000000:ℚ) (10429139622668,10429139622674) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (5214923/8000000:ℚ) (5075131055602,5075131055628) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw185,pw186,pw187,pw188]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw80.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private def pw190 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_sharp box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt30 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw189,pw189,pw190,pw27] (by decide +kernel) (gx:=gap4Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def pw191 := cornerPower qLo qHi (401031/1600000:ℚ) (1115653688321,1115653688340) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (1031/1600000:ℚ) (87620244,87620247) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1598969/1600000:ℚ) (9989788822895,9989788822898) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (1198969/1600000:ℚ) (6329729256524,6329729256547) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_sharp box_10010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt36 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw195,pw129,pw169,pw170] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def pw196 := cornerPower qLo qHi (1708281/4000000:ℚ) (2596302413128,2596302413154) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (291719/4000000:ℚ) (157669114698,157669114705) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (4291719/4000000:ℚ) (11180322839419,11180322839431) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (2291719/4000000:ℚ) (4136183034177,4136183034204) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw201 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw200,pw56,pw201,pw27] (by decide +kernel) (gx:=gap1Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def pw202 := cornerPower qLo qHi (139961/250000:ℚ) (3987454008059,3987454008086) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (360039/250000:ℚ) (17826791196683,17826791196755) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw202,pw202,pw203,pw202]⟩

private def pw204 := cornerPower qLo qHi (389961/500000:ℚ) (6743807331746,6743807331767) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (110039/500000:ℚ) (907838533377,907838533394) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (610039/500000:ℚ) (13706327366298,13706327366330) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw204,pw205,pw206,pw205]⟩

private def gap15Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw207 := cornerPower (2-qHi) (2-qLo) (64/93:ℚ) (8563241246963,8563241247000) (by decide +kernel)

private def pw208 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_sharp box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt39 pt38 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw51,pw207,pw208] (by decide +kernel) (gx:=gap15Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def pw209 := cornerPower qLo qHi (406913/4000000:ℚ) (267197330107,267197330117) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (93087/4000000:ℚ) (25792015169,25792015173) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (3593087/4000000:ℚ) (8436319475172,8436319475185) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (4093087/4000000:ℚ) (10371351079636,10371351079642) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw38,pw19,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (4666711/32000000:ℚ) (472879978016,472879978029) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (1333289/32000000:ℚ) (64922323012,64922323018) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (29333289/32000000:ℚ) (8711752079540,8711752079551) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (31333289/32000000:ℚ) (9671795662159,9671795662164) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw38,pw79,![pw213,pw214,pw215,pw216]⟩

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_sharp box_110000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt34 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw123,pw92,pw83,pw169] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_110000001 : RayRectangle := box_11000000.half true true

private def pw217 := cornerPower qLo qHi (3039059/16000000:ℚ) (718850207108,718850207123) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (960941/16000000:ℚ) (115901734914,115901734921) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (14960941/16000000:ℚ) (8990436827763,8990436827772) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw217,pw218,pw219,pw219]⟩

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_sharp box_110000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw184,pw58,pw94] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw220 := cornerPower qLo qHi (695843/3200000:ℚ) (890722625770,890722625788) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (504157/3200000:ℚ) (534483344289,534483344302) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (2904157/3200000:ℚ) (8574833740192,8574833740204) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (3304157/3200000:ℚ) (10520779842124,10520779842130) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw220,pw221,pw222,pw223]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_sharp box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt24 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw81,pw50,pw160] (by decide +kernel) (gx:=gap14Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def pw224 := cornerPower qLo qHi (2225233/8000000:ℚ) (1315871146472,1315871146493) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (774767/8000000:ℚ) (247159101682,247159101692) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (7774767/8000000:ℚ) (9557456657176,9557456657182) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (6774767/8000000:ℚ) (7683739698917,7683739698933) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw224,pw225,pw226,pw227]⟩

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_sharp box_11000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt43 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw122,pw17,pw50] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw228 := cornerPower qLo qHi (2445311/8000000:ℚ) (1528027690440,1528027690463) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1554689/8000000:ℚ) (745390816379,745390816395) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (7554689/8000000:ℚ) (9132224925302,9132224925311) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw228,pw229,pw230,pw230]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_sharp box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw158,pw94,pw69] (by decide +kernel) (gx:=gap14Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw231 := cornerPower qLo qHi (4359527/16000000:ℚ) (1273510138643,1273510138664) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (5640473/16000000:ℚ) (1915675363030,1915675363054) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (13640473/16000000:ℚ) (7765636766903,7765636766919) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (19640473/16000000:ℚ) (13839242455029,13839242455062) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def pw236 := cornerPower (2-qHi) (2-qLo) (64/85:ℚ) (8888965357682,8888965357712) (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_sharp box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt44 pt25 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw235,pw70,pw236] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw237 := cornerPower qLo qHi (2885467/8000000:ℚ) (1986376256078,1986376256102) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (3114533/8000000:ℚ) (2242051265888,2242051265914) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (7114533/8000000:ℚ) (8303406927053,8303406927066) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (9114533/8000000:ℚ) (12296437447418,12296437447438) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw242 := cornerPower (2-qHi) (2-qLo) (64/79:ℚ) (9163175764539,9163175764562) (by decide +kernel)

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_sharp box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw241,pw56,pw83,pw242] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def pw243 := cornerPower qLo qHi (22729/50000:ℚ) (2866323493831,2866323493858) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (8521/50000:ℚ) (605325412374,605325412389) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (52271/50000:ℚ) (10729394196767,10729394196775) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (33521/50000:ℚ) (5305990232407,5305990232433) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw243,pw244,pw245,pw246]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_sharp box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt45 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw159,pw81,pw41,pw15] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw247 := cornerPower qLo qHi (1928359/4000000:ℚ) (3146078830746,3146078830773) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (1071641/4000000:ℚ) (1239893940202,1239893940222) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (4071641/4000000:ℚ) (10285354116860,10285354116865) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (3071641/4000000:ℚ) (6579931721985,6579931722007) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_sharp box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt49 pt46 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw113,pw69,pw83] (by decide +kernel) (gx:=gap14Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw252 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (6302029/16000000:ℚ) (2283817681389,2283817681414) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (3697971/16000000:ℚ) (981105774942,981105774960) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (15697971/16000000:ℚ) (9702465807725,9702465807730) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (13697971/16000000:ℚ) (7817583012566,7817583012582) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw13,pw252,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (7182341/16000000:ℚ) (2809729519631,2809729519658) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (6817659/16000000:ℚ) (2586995252225,2586995252251) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (14817659/16000000:ℚ) (8854351070938,8854351070948) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (16817659/16000000:ℚ) (10821996780971,10821996780980) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw252,![pw257,pw258,pw259,pw260]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw39.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw261 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private def pw262 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_sharp box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt51 pt48 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw200,pw94,pw262] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def pw263 := cornerPower qLo qHi (2148437/4000000:ℚ) (3733871724116,3733871724144) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (1851563/4000000:ℚ) (2949823087971,2949823087998) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (3851563/4000000:ℚ) (9418249346268,9418249346275) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw263,pw264,pw265,pw265]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw241.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw241 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_sharp box_1100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt50 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw159,pw169,pw190] (by decide +kernel) (gx:=gap9Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw266 := cornerPower qLo qHi (3765779/8000000:ℚ) (3029315772474,3029315772501) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (6234221/8000000:ℚ) (6734978429963,6734978429983) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (12234221/8000000:ℚ) (19606673728551,19606673728643) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw266,pw267,pw267,pw268]⟩

private def pw269 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_sharp box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt48 pt26 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw104,pw29,pw269] (by decide +kernel) (gx:=gap10Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw270 := cornerPower qLo qHi (2588593/4000000:ℚ) (5017045968714,5017045968740) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (3411407/4000000:ℚ) (7770288805432,7770288805448) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (5411407/4000000:ℚ) (16144576511651,16144576511706) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw270,pw271,pw271,pw272]⟩

private def pw273 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw274 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_sharp box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw273,pw15,pw58,pw274] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw275 := cornerPower qLo qHi (3229727/4000000:ℚ) (7124693937212,7124693937231) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (1270273/4000000:ℚ) (1623418332380,1623418332403) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (4770273/4000000:ℚ) (13219744813288,13219744813316) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw275,pw276,pw277,pw276]⟩

private def pw278 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw279 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_sharp box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt40 pt49 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw278,pw49,pw242,pw279] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw280 := cornerPower qLo qHi (1669883/2000000:ℚ) (7513248850751,7513248850768) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (830117/2000000:ℚ) (2481518861332,2481518861359) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (2330117/2000000:ℚ) (12739684371535,12739684371558) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw280,pw281,pw282,pw281]⟩

private def pw283 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private def pw284 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_sharp box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt56 pt50 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw283,pw284,pw104] (by decide +kernel) (gx:=gap14Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw285 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (8429/12800:ℚ) (5157438371260,5157438371286) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (4371/12800:ℚ) (1821420728236,1821420728260) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (13971/12800:ℚ) (11488315351258,11488315351272) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (7571/12800:ℚ) (4350494713629,4350494713657) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw13,pw285,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower qLo qHi (1019199/2000000:ℚ) (3435333725202,3435333725230) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (730801/2000000:ℚ) (2027708298057,2027708298082) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (1980801/2000000:ℚ) (9848279277280,9848279277284) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (1730801/2000000:ℚ) (7952277452235,7952277452250) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw252,pw3,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (5488203/8000000:ℚ) (5503073612308,5503073612333) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (3511797/8000000:ℚ) (2711938792437,2711938792464) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (8511797/8000000:ℚ) (11032782429390,11032782429400) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (5511797/8000000:ℚ) (5540617663371,5540617663396) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw252,pw285,![pw294,pw295,pw296,pw297]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw298 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw299 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_sharp box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt58 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw298,pw261,pw299,pw136] (by decide +kernel) (gx:=gap16Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half false true

private def pw300 := cornerPower qLo qHi (5708281/8000000:ℚ) (5856913869876,5856913869900) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (4291719/8000000:ℚ) (3726774279807,3726774279835) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (8291719/8000000:ℚ) (10584087947345,10584087947352) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (6291719/8000000:ℚ) (6833695944144,6833695944164) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw3,pw285,![pw300,pw301,pw302,pw303]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_sharp box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt60 pt53 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw68,pw41,pw58] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw304 := cornerPower qLo qHi (889961/1000000:ℚ) (8312944757626,8312944757639) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (610039/1000000:ℚ) (4568775788773,4568775788800) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (1110039/1000000:ℚ) (11799385935461,11799385935477) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw304,pw305,pw306,pw305]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw27.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw307 := cornerPower (2-qHi) (2-qLo) (64/75:ℚ) (9362927960774,9362927960793) (by decide +kernel)

private def pw308 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt57 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw57,pw307,pw308] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw309 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (2001031/3200000:ℚ) (4751516370914,4751516370941) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (1598969/3200000:ℚ) (3329929607630,3329929607657) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (3198969/3200000:ℚ) (9994893930173,9994893930176) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (2798969/3200000:ℚ) (8087819218957,8087819218972) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw3,pw309,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (473703/800000:ℚ) (4358009062969,4358009062996) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (526297/800000:ℚ) (5149441846118,5149441846144) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (726297/800000:ℚ) (8579659085126,8579659085138) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (926297/800000:ℚ) (12615345278782,12615345278805) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw285,pw3,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (10885467/16000000:ℚ) (5430986196671,5430986196696) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (11114533/16000000:ℚ) (5613236545807,5613236545832) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (15114533/16000000:ℚ) (9137163720392,9137163720401) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (17114533/16000000:ℚ) (11126340333943,11126340333954) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw285,pw309,![pw318,pw319,pw320,pw321]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw322 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_sharp box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw298,pw322,pw17,pw307] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def pw323 := cornerPower qLo qHi (10445311/16000000:ℚ) (5087063421085,5087063421111) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (9554689/16000000:ℚ) (4416939638642,4416939638670) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (15554689/16000000:ℚ) (9562479096826,9562479096832) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw309,pw309,![pw323,pw324,pw325,pw325]⟩

private def pw326 := cornerPower qLo qHi (5928359/8000000:ℚ) (6218826292517,6218826292539) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (5071641/8000000:ℚ) (4855904894593,4855904894619) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (8071641/8000000:ℚ) (10142306672024,10142306672028) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (7071641/8000000:ℚ) (8224204570964,8224204570978) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw309,pw285,![pw326,pw327,pw328,pw329]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw57.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_sharp box_11110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt61 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw102,pw69,pw94] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw330 := cornerPower qLo qHi (6148437/8000000:ℚ) (6588685089437,6588685089458) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (5851563/8000000:ℚ) (6091628384997,6091628385020) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (7851563/8000000:ℚ) (9707516233217,9707516233221) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw285,pw285,![pw330,pw331,pw332,pw332]⟩

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_sharp box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw104,pw161,pw40,pw41] (by decide +kernel) (gx:=gap21Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw333 := cornerPower qLo qHi (6588593/8000000:ℚ) (7351770315336,7351770315354) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (7411407/8000000:ℚ) (8859233871534,8859233871544) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (9411407/8000000:ℚ) (12937256664114,12937256664139) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw285,![pw333,pw334,pw334,pw335]⟩

private def pw336 := cornerPower (2-qHi) (2-qLo) (64/87:ℚ) (8803577651100,8803577651132) (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_sharp box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt68 pt55 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw50,pw94,pw336] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw337 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (12827969/16000000:ℚ) (7045368288199,7045368288219) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (9172031/16000000:ℚ) (4139870240784,4139870240812) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (17172031/16000000:ℚ) (11185644520880,11185644520891) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (11172031/16000000:ℚ) (5659331141274,5659331141298) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw3,pw337,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower qLo qHi (21229/25600:ℚ) (7432347728356,7432347728374) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (17171/25600:ℚ) (5310032343066,5310032343091) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (26771/25600:ℚ) (10734635644016,10734635644025) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (20371/25600:ℚ) (6961902691834,6961902691854) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw309,pw337,![pw342,pw343,pw344,pw345]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw27.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_sharp box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt70 pt67 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw279,pw41,pw29] (by decide +kernel) (gx:=gap20Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw346 := cornerPower qLo qHi (13708281/16000000:ℚ) (7826911033271,7826911033287) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (12291719/16000000:ℚ) (6584307868853,6584307868875) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (16291719/16000000:ℚ) (10290514448829,10290514448834) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (14291719/16000000:ℚ) (8361429822232,8361429822245) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw285,pw337,![pw346,pw347,pw348,pw349]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_sharp box_11111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt71 pt68 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw104,pw69,pw94] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw350 := cornerPower qLo qHi (1889961/2000000:ℚ) (9142103500914,9142103500922) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (1610039/2000000:ℚ) (7090986798778,7090986798797) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (2110039/2000000:ℚ) (10885966646074,10885966646084) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw285,pw0,![pw350,pw351,pw352,pw351]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw136.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw353 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_sharp box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt62 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw278,pw160,pw353] (by decide +kernel) (gx:=gap18Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw354 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (5201031/6400000:ℚ) (7197967570469,7197967570487) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (4798969/6400000:ℚ) (6336200652968,6336200652990) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (6398969/6400000:ℚ) (9997446844775,9997446844778) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (5998969/6400000:ℚ) (9025208300560,9025208300569) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw285,pw354,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower qLo qHi (1273703/1600000:ℚ) (6966370913069,6966370913088) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (1326297/1600000:ℚ) (7427771425374,7427771425392) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (1526297/1600000:ℚ) (9279797315935,9279797315943) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (1726297/1600000:ℚ) (11279677498230,11279677498242) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw337,pw285,![pw359,pw360,pw361,pw362]⟩

private def pw363 := cornerPower qLo qHi (26885467/32000000:ℚ) (7587968023510,7587968023527) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (27114533/32000000:ℚ) (7690690897300,7690690897317) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (31114533/32000000:ℚ) (9564990681819,9564990681825) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (33114533/32000000:ℚ) (10557625748987,10557625748994) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw337,pw354,![pw363,pw364,pw365,pw366]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw27.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_sharp box_111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw15,pw17,pw299] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pw367 := cornerPower qLo qHi (14148437/16000000:ℚ) (8228956146722,8228956146736) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (13851563/16000000:ℚ) (7956970439182,7956970439197) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (15851563/16000000:ℚ) (9853357579014,9853357579018) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw337,pw337,![pw367,pw368,pw369,pw369]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw278.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_sharp box_111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt72 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw136,pw169,pw69] (by decide +kernel) (gx:=gap22Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw370 := cornerPower qLo qHi (14588593/16000000:ℚ) (8638385548806,8638385548817) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (15411407/16000000:ℚ) (9423244666636,9423244666643) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (17411407/16000000:ℚ) (11433787874502,11433787874515) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw337,![pw370,pw371,pw371,pw372]⟩

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_sharp box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt69 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw58,pw17,pw201] (by decide +kernel) (gx:=gap23Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def pw373 := cornerPower qLo qHi (3889961/4000000:ℚ) (9567502510235,9567502510241) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (3610039/4000000:ℚ) (8499491341077,8499491341090) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (4110039/4000000:ℚ) (10439514246065,10439514246071) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw337,pw0,![pw373,pw374,pw375,pw374]⟩

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt73 pt77 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw353,pw190,pw17] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def box_11111111000 : RayRectangle := box_1111111100.half true false

private def pw376 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (11601031/12800000:ℚ) (8556593309957,8556593309969) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (11198969/12800000:ℚ) (8091360882948,8091360882963) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (12798969/12800000:ℚ) (9998723392310,9998723392313) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (12398969/12800000:ℚ) (9507992961982,9507992961988) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw337,pw376,![pw377,pw378,pw379,pw380]⟩

private def pw381 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (2873703/3200000:ℚ) (8432753738846,8432753738858) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (2926297/3200000:ℚ) (8678674653169,8678674653181) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (3126297/3200000:ℚ) (9637415528948,9637415528953) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (3326297/3200000:ℚ) (10632732235803,10632732235810) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw381,pw337,![pw382,pw383,pw384,pw385]⟩

private def pw386 := cornerPower qLo qHi (58885467/64000000:ℚ) (8763326114305,8763326114316) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (59114533/64000000:ℚ) (8817418240215,8817418240226) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (63114533/64000000:ℚ) (9781602822372,9781602822376) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (65114533/64000000:ℚ) (10277417029372,10277417029377) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw381,pw376,![pw386,pw387,pw388,pw389]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw136.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw390 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw136.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw136 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_sharp box_11111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt80 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw50,pw17,pw69] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_11111111001 : RayRectangle := box_1111111100.half true true

private def pw391 := cornerPower qLo qHi (29708281/32000000:ℚ) (8888927595247,8888927595257) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (28291719/32000000:ℚ) (8226580232231,8226580232245) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (32291719/32000000:ℚ) (10144873417766,10144873417770) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (30291719/32000000:ℚ) (9167197545964,9167197545973) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw337,pw381,![pw391,pw392,pw393,pw394]⟩

private def pw395 := cornerPower qLo qHi (30148437/32000000:ℚ) (9098566335457,9098566335466) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (29851563/32000000:ℚ) (8956972288457,8956972288467) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (31851563/32000000:ℚ) (9926578849374,9926578849377) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw381,pw381,![pw395,pw396,pw397,pw397]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw353.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw353 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_sharp box_11111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt83 pt82 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw50,pw40,pw169] (by decide +kernel) (gx:=gap26Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 true check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def pw398 := cornerPower qLo qHi (30588593/32000000:ℚ) (9310003152162,9310003152169) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (31411407/32000000:ℚ) (9710041809694,9710041809699) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (33411407/32000000:ℚ) (10708035038126,10708035038134) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw381,![pw398,pw399,pw399,pw400]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw50.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_sharp box_1111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt84 pt78 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw94,pw17,pw299] (by decide +kernel) (gx:=gap29Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw401 := cornerPower qLo qHi (7889961/8000000:ℚ) (9782869128437,9782869128442) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (7610039/8000000:ℚ) (9238498511145,9238498511153) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (8110039/8000000:ℚ) (10218885011895,10218885011900) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw381,pw0,![pw401,pw402,pw403,pw402]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt79 pt84 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw83,pw169,pw17] (by decide +kernel) (gx:=gap26Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def box_111111111100 : RayRectangle := box_11111111110.half false false

private def pw404 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (61708281/64000000:ℚ) (9438428733590,9438428733597) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (60291719/64000000:ℚ) (9097333472030,9097333472038) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (64291719/64000000:ℚ) (10072340577051,10072340577054) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (62291719/64000000:ℚ) (9580258605587,9580258605593) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw381,pw404,![pw405,pw406,pw407,pw408]⟩

private def pw409 := cornerPower qLo qHi (6073703/6400000:ℚ) (9204060663466,9204060663474) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (6126297/6400000:ℚ) (9330702833479,9330702833486) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (6326297/6400000:ℚ) (9818090006877,9818090006882) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (6526297/6400000:ℚ) (10314575393551,10314575393556) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw404,pw381,![pw409,pw410,pw411,pw412]⟩

private def pw413 := cornerPower qLo qHi (62148437/64000000:ℚ) (9545355411180,9545355411186) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (61851563/64000000:ℚ) (9473187281281,9473187281288) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (63851563/64000000:ℚ) (9963264463796,9963264463799) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw404,pw404,![pw413,pw414,pw415,pw415]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw50.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_sharp box_111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw58,pw40,pw169] (by decide +kernel) (gx:=gap30Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111111111101 : RayRectangle := box_11111111110.half false true

private def pw416 := cornerPower qLo qHi (62588593/64000000:ℚ) (9652725996817,9652725996823) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (63411407/64000000:ℚ) (9854627305413,9854627305417) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (65411407/64000000:ℚ) (10351783228554,10351783228559) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw404,![pw416,pw417,pw417,pw418]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw58.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_sharp box_111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt89 pt85 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw17,pw17,pw69] (by decide +kernel) (gx:=gap31Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 false check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw419 := cornerPower qLo qHi (15889961/16000000:ℚ) (9891214669257,9891214669261) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (15610039/16000000:ℚ) (9616467107670,9616467107675) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (16110039/16000000:ℚ) (10109223862778,10109223862781) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw404,pw0,![pw419,pw420,pw421,pw420]⟩

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt86 pt89 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw94,pw40,pw17] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def box_11111111111100 : RayRectangle := box_1111111111110.half false false

private def pw422 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (125708281/128000000:ℚ) (9717717154804,9717717154809) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (124291719/128000000:ℚ) (9544727968163,9544727968169) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (128291719/128000000:ℚ) (10036146232919,10036146232922) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (126291719/128000000:ℚ) (9789298990675,9789298990679) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw404,pw422,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower qLo qHi (12473703/12800000:ℚ) (9598985296944,9598985296949) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (12526297/12800000:ℚ) (9663212654961,9663212654966) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (12726297/12800000:ℚ) (9908890936658,9908890936662) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (12926297/12800000:ℚ) (10156838211576,10156838211580) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw422,pw404,![pw427,pw428,pw429,pw430]⟩

private def pw431 := cornerPower qLo qHi (126148437/128000000:ℚ) (9771701806199,9771701806204) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (125851563/128000000:ℚ) (9735278416982,9735278416987) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (127851563/128000000:ℚ) (9981625994684,9981625994687) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw422,pw422,![pw431,pw432,pw433,pw433]⟩

private def pw434 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw58.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw58 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_sharp box_11111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw94,pw40,pw40] (by decide +kernel) (gx:=gap32Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11111111111101 : RayRectangle := box_1111111111110.half false true

private def pw435 := cornerPower qLo qHi (126588593/128000000:ℚ) (9825796755430,9825796755434) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (127411407/128000000:ℚ) (9927215442078,9927215442082) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (129411407/128000000:ℚ) (10175330530783,10175330530787) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw0,pw422,![pw435,pw436,pw436,pw437]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw94.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_sharp box_11111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt94 pt90 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw17,pw169] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 false check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw438 := cornerPower qLo qHi (31889961/32000000:ℚ) (9945552439793,9945552439797) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (31610039/32000000:ℚ) (9807541607036,9807541607040) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (32110039/32000000:ℚ) (10054557193023,10054557193026) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw422,pw0,![pw438,pw439,pw440,pw439]⟩

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt91 pt94 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw40,pw17] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_11111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_1111111111111 : CornerCheck form profiles criticalQ box_1111111111111 :=
  cornerCheck_split box_1111111111111 false check_11111111111110 check_11111111111111

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_split box_111111111111 true check_1111111111110 check_1111111111111

private theorem check_11111111111 : CornerCheck form profiles criticalQ box_11111111111 :=
  cornerCheck_split box_11111111111 false check_111111111110 check_111111111111

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_split box_1111111111 true check_11111111110 check_11111111111

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 false check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 true check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (43/160:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (247/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (207/800:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (239/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (57/400:ℚ), (3/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(23976563/100000000:ℚ), (8358711/25000000:ℚ), (42588593/100000000:ℚ)], ![(19976563/100000000:ℚ), (8358711/25000000:ℚ), (46588593/100000000:ℚ)], ![(18101563/100000000:ℚ), (9827461/25000000:ℚ), (42588593/100000000:ℚ)], ![(18101563/100000000:ℚ), (8827461/25000000:ℚ), (46588593/100000000:ℚ)], ![(193/800:ℚ), (263/800:ℚ), (43/100:ℚ)], ![(161/800:ℚ), (263/800:ℚ), (47/100:ℚ)], ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)], ![(69/400:ℚ), (143/400:ℚ), (47/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) (cornerShift 0 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfThinBandBox100Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (17/50:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (9/25:ℚ), (7/50:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (33/100:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (7/20:ℚ), (7/50:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(10592509/50000000:ℚ), (16289027/50000000:ℚ), (180613/390625:ℚ)], ![(10592509/50000000:ℚ), (15289027/50000000:ℚ), (376851/781250:ℚ)], ![(8467509/50000000:ℚ), (18414027/50000000:ℚ), (180613/390625:ℚ)], ![(7467509/50000000:ℚ), (18414027/50000000:ℚ), (376851/781250:ℚ)], ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)], ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)], ![(17/100:ℚ), (9/25:ℚ), (47/100:ℚ)], ![(3/20:ℚ), (9/25:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (43/160:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (247/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (9/80:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (131/400:ℚ), (61/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (207/800:ℚ), (137/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (239/800:ℚ), (137/800:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (41/400:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (131/400:ℚ), (57/400:ℚ), (3/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(23976563/100000000:ℚ), (8358711/25000000:ℚ), (42588593/100000000:ℚ)], ![(19976563/100000000:ℚ), (8358711/25000000:ℚ), (46588593/100000000:ℚ)], ![(18101563/100000000:ℚ), (9827461/25000000:ℚ), (42588593/100000000:ℚ)], ![(18101563/100000000:ℚ), (8827461/25000000:ℚ), (46588593/100000000:ℚ)], ![(193/800:ℚ), (263/800:ℚ), (43/100:ℚ)], ![(161/800:ℚ), (263/800:ℚ), (47/100:ℚ)], ![(69/400:ℚ), (159/400:ℚ), (43/100:ℚ)], ![(69/400:ℚ), (143/400:ℚ), (47/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · refine ⟨cornerShift 1 HlawkaHalfThinBandBox011Chart1.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox011Chart1.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 0 HlawkaHalfThinBandBox100Chart0.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox100Chart0.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

