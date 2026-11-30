-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_100_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:19:03.645636+00:00
-- url     : https://prove2.me/submissions/96db03ea-a13e-4c57-a1a6-53f1887d9af9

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

namespace HlawkaCompactBox1000Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(-710167/4194304:ℚ), (778771/4194304:ℚ), (-109563/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(159888783/500000000:ℚ), (170066439/500000000:ℚ), (85022389/250000000:ℚ)],
  cornerProfileOf 2 ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(63955579/200000000:ℚ), (34001577/100000000:ℚ), (68041267/200000000:ℚ)],
  cornerProfileOf 2 ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(279709439/1000000000:ℚ), (71859861/200000000:ℚ), (45123907/125000000:ℚ)],
  cornerProfileOf 2 ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(27958681/100000000:ℚ), (178765681/500000000:ℚ), (90720457/250000000:ℚ)],
  cornerProfileOf 2 ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(53029093/200000000:ℚ), (181787819/500000000:ℚ), (371278897/1000000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(281639877/1000000000:ℚ), (362405633/1000000000:ℚ), (35595449/100000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(140509787/500000000:ℚ), (356335207/1000000000:ℚ), (362645219/1000000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(132833701/500000000:ℚ), (356991957/1000000000:ℚ), (377340641/1000000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)] ![(249761347/1000000000:ℚ), (187460069/500000000:ℚ), (75063703/200000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)] ![(249761347/1000000000:ℚ), (46224297/125000000:ℚ), (380444277/1000000000:ℚ)]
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

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (4016137/8388608:ℚ) (3111716382507,3111716382535) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (12761079/8388608:ℚ) (19443578617954,19443578618044) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (4616741/16777216:ℚ) (1293635021237,1293635021258) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (13005349/16777216:ℚ) (6678923971437,6678923971458) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (20549083/16777216:ℚ) (13790870796704,13790870796737) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (444167/4194304:ℚ) (284761639804,284761639814) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (3750137/4194304:ℚ) (8374339838687,8374339838700) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (4638471/4194304:ℚ) (11729690213835,11729690213850) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (5192201/16777216:ℚ) (1558368596107,1558368596129) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3196407/16777216:ℚ) (722329500963,722329500978) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (11585015/16777216:ℚ) (5560336915098,5560336915123) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (13580809/16777216:ℚ) (7153351217734,7153351217753) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := pw3.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_leaf box_000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw17 := cornerPower qLo qHi (150151/2097152:ℚ) (153128764209,153128764216) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (2247303/2097152:ℚ) (11158328790578,11158328790590) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (1947001/2097152:ℚ) (8889210506387,8889210506397) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (143865/8388608:ℚ) (15899249868,15899249871) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (4050439/8388608:ℚ) (3153945519134,3153945519161) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (8532473/8388608:ℚ) (10273182033754,10273182033759) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (3703263/16777216:ℚ) (912116035455,912116035473) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (13073953/16777216:ℚ) (6734851028737,6734851028758) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (4685345/16777216:ℚ) (1324235222986,1324235223007) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (12091871/16777216:ℚ) (5950815756867,5950815756891) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw23,pw24,pw25,pw26]⟩

private def gap2Cap : ℚ := pw15.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw27 := cornerPower qLo qHi (3990993/33554432:ℚ) (342321697793,342321697804) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (21174831/33554432:ℚ) (4820793672392,4820793672418) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (12786223/33554432:ℚ) (2167148339557,2167148339583) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (29156817/33554432:ℚ) (8003902426861,8003902426876) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (13799935/33554432:ℚ) (2445715868828,2445715868855) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (11365889/33554432:ℚ) (1798189500090,1798189500113) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (19754497/33554432:ℚ) (4318427388427,4318427388454) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (22188543/33554432:ℚ) (5191672425890,5191672425916) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw36.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw37 := cornerPower qLo qHi (1111933/4194304:ℚ) (1219383416555,1219383416575) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (2033795/4194304:ℚ) (3175138778009,3175138778037) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3209085/4194304:ℚ) (6541881094615,6541881094636) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw37,pw38,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (12310997/33554432:ℚ) (2040880205650,2040880205675) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (21243435/33554432:ℚ) (4845572353247,4845572353274) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (12854827/33554432:ℚ) (2185606792276,2185606792301) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (20699605/33554432:ℚ) (4650441128021,4650441128048) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw40,pw41,pw42,pw43]⟩

private def gap4Cap : ℚ := pw35.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw44 := cornerPower qLo qHi (21206461/67108864:ℚ) (1610737367827,1610737367850) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (37513795/67108864:ℚ) (3977920385632,3977920385660) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (29125187/67108864:ℚ) (2663381615924,2663381615951) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (46372285/67108864:ℚ) (5566466693122,5566466693147) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (31015403/67108864:ℚ) (2942501363831,2942501363858) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (27704853/67108864:ℚ) (2460476997876,2460476997902) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (36093461/67108864:ℚ) (3741865706806,3741865706834) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (39404011/67108864:ℚ) (4300254253939,4300254253966) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw35,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw53.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw53 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt11 pt8 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw54 := cornerPower qLo qHi (6527733/16777216:ℚ) (2239921065803,2239921065828) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (8152331/16777216:ℚ) (3185755039806,3185755039834) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (10722037/16777216:ℚ) (4918308648248,4918308648274) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw54,pw55,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (29526465/67108864:ℚ) (2721776160844,2721776160871) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (37582399/67108864:ℚ) (3989456663033,3989456663061) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (29193791/67108864:ℚ) (2673331822694,2673331822720) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (37915073/67108864:ℚ) (4045572916933,4045572916960) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw35,pw7,![pw57,pw58,pw59,pw60]⟩

private def gap6Cap : ℚ := pw52.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt10 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw61 := cornerPower qLo qHi (55637397/134217728:ℚ) (2476521257326,2476521257353) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (70191723/134217728:ℚ) (3579274851882,3579274851909) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (61803115/134217728:ℚ) (2925400920695,2925400920722) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (80803221/134217728:ℚ) (4474083102793,4474083102820) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw35,pw52,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (65446339/134217728:ℚ) (3203401128808,3203401128835) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (60382781/134217728:ℚ) (2819561845395,2819561845422) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (68771389/134217728:ℚ) (3465162311053,3465162311081) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (73834947/134217728:ℚ) (3878165038213,3878165038241) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw52,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw70.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw70 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt15 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def pw71 := cornerPower qLo qHi (4303867/8388608:ℚ) (3472391154701,3472391154728) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (4084741/8388608:ℚ) (3196384374588,3196384374616) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw71,pw72,pw72,pw71]⟩

private def gap8Cap : ℚ := pw69.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_leaf box_001111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt14 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 true check_001111110 check_001111111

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

private def box_0100 : RayRectangle := box_010.half false false

private def pw73 := cornerPower qLo qHi (6681139/16777216:ℚ) (2323924496033,2323924496058) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (18484685/16777216:ℚ) (11660428016753,11660428016768) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (15069747/16777216:ℚ) (8435652118876,8435652118888) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw73,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (315521/524288:ℚ) (4471464202123,4471464202150) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (53377/524288:ℚ) (267531690140,267531690150) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (470911/524288:ℚ) (8435124228624,8435124228636) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw76,pw77,pw78,pw76]⟩

private def gap9Cap : ℚ := pw15.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw79 := cornerPower qLo qHi (5792805/8388608:ℚ) (5560789548905,5560789548930) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (10984411/8388608:ℚ) (15331276096354,15331276096401) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw79,pw79,pw80,pw79]⟩

private def pw81 := cornerPower qLo qHi (15001143/16777216:ℚ) (8374866321807,8374866321820) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (6612535/16777216:ℚ) (2286216643745,2286216643770) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (18553289/16777216:ℚ) (11729094025342,11729094025358) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw81,pw82,pw83,pw82]⟩

private def gap10Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw84 := cornerPower qLo qHi (23608877/33554432:ℚ) (5728178519155,5728178519179) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (1556947/33554432:ℚ) (76999950357,76999950363) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (26722771/33554432:ℚ) (6971035445389,6971035445409) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (15220269/33554432:ℚ) (2856529322237,2856529322264) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw84,pw85,pw86,pw87]⟩

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt19 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw88 := cornerPower qLo qHi (9352203/16777216:ℚ) (3960290589219,3960290589246) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (3230709/16777216:ℚ) (734654040616,734654040632) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (11619317/16777216:ℚ) (5586453640702,5586453640727) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw88,pw89,pw90,pw88]⟩

private def pw91 := cornerPower qLo qHi (40824345/67108864:ℚ) (4548507820065,4548507820092) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (17895911/67108864:ℚ) (1230807673197,1230807673217) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (43061735/67108864:ℚ) (4949897089920,4949897089946) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (32435737/67108864:ℚ) (3158918311305,3158918311333) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw91,pw92,pw93,pw94]⟩

private def gap11Cap : ℚ := pw35.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt12 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw95 := cornerPower qLo qHi (17959937/33554432:ℚ) (3713382812493,3713382812521) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (11400191/33554432:ℚ) (1806798515890,1806798515914) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (19788799/33554432:ℚ) (4330318392709,4330318392736) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw95,pw96,pw97,pw95]⟩

private def pw98 := cornerPower qLo qHi (75255281/134217728:ℚ) (3997071105284,3997071105311) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (50573839/134217728:ℚ) (2128922327460,2128922327485) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (75739663/134217728:ℚ) (4037924483266,4037924483293) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (66866673/134217728:ℚ) (3314286755238,3314286755266) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw35,pw52,![pw98,pw99,pw100,pw101]⟩

private def gap12Cap : ℚ := pw52.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt16 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def pw102 := cornerPower qLo qHi (39335407/67108864:ℚ) (4288393812039,4288393812066) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (27773457/67108864:ℚ) (2470140759475,2470140759501) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (36162065/67108864:ℚ) (3753144675841,3753144675868) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (30946799/67108864:ℚ) (2932192126668,2932192126695) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw35,pw7,![pw102,pw103,pw104,pw105]⟩

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_leaf box_011010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt17 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw106 := cornerPower qLo qHi (22119939/33554432:ℚ) (5166253696205,5166253696231) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (11434493/33554432:ℚ) (1815422697708,1815422697732) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (19823101/33554432:ℚ) (4342221460313,4342221460340) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (13731331/33554432:ℚ) (2426473212554,2426473212580) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw106,pw107,pw108,pw109]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw53.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw53 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt27 pt24 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw110 := cornerPower qLo qHi (13512205/16777216:ℚ) (7096162580067,7096162580086) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3265011/16777216:ℚ) (747055365110,747055365127) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (11653619/16777216:ℚ) (5612615506258,5612615506282) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (5123597/16777216:ℚ) (1525859684164,1525859684187) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw110,pw111,pw112,pw113]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw36.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt28 pt22 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw114 := cornerPower qLo qHi (33417819/33554432:ℚ) (9935546965556,9935546965560) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (8251995/33554432:ℚ) (1082568064953,1082568064972) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (33691045/33554432:ℚ) (10064606719498,10064606719501) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw114,pw115,pw116,pw115]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt22 pt21 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def box_011110 : RayRectangle := box_01111.half true false

private def pw117 := cornerPower qLo qHi (50633287/67108864:ℚ) (6398670097983,6398670098005) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (8086969/67108864:ℚ) (349485208025,349485208036) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (50030009/67108864:ℚ) (6278257622382,6278257622405) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (25467463/67108864:ℚ) (2153064137083,2153064137108) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (70251171/67108864:ℚ) (10752242196237,10752242196245) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (11530915/67108864:ℚ) (613248704090,613248704105) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (63966557/67108864:ℚ) (9268087509646,9268087509654) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw121,pw122,pw123,pw122]⟩

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_leaf box_011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_011111 : RayRectangle := box_01111.half true true

private def box_0111110 : RayRectangle := box_011111.half false false

private def pw124 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (60442229/67108864:ℚ) (8471888487753,8471888487765) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1721973/67108864:ℚ) (30110313398,30110313403) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (56998283/67108864:ℚ) (7719647127244,7719647127260) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (18499189/67108864:ℚ) (1297214746737,1297214746758) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw124,pw35,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (31928881/33554432:ℚ) (9243115762335,9243115762343) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (1625551/33554432:ℚ) (82446395684,82446395690) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (26791375/33554432:ℚ) (6999421830626,6999421830646) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (6763057/33554432:ℚ) (789749277438,789749277455) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw124,pw7,![pw129,pw130,pw131,pw132]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111110 : CornerCheck form profiles criticalQ box_0111110 :=
  cornerCheck_leaf box_0111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt29 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0111111 : RayRectangle := box_011111.half false true

private def box_01111110 : RayRectangle := box_0111111.half true false

private def pw133 := cornerPower qLo qHi (124299991/134217728:ℚ) (8854402800000,8854402800010) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1529129/134217728:ℚ) (8314538490,8314538493) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (110581033/134217728:ℚ) (7356280975275,7356280975293) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (32025303/134217728:ℚ) (1031932924518,1031932924536) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw124,pw52,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (143917875/134217728:ℚ) (11169456952299,11169456952310) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (18088755/134217728:ℚ) (417298407494,417298407506) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (124517581/134217728:ℚ) (8878982034176,8878982034186) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw52,![pw137,pw138,pw139,pw138]⟩

private def pw140 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap16Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw140.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw140 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01111110 : CornerCheck form profiles criticalQ box_01111110 :=
  cornerCheck_leaf box_01111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt35 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_01111111 : RayRectangle := box_0111111.half true true

private def pw141 := cornerPower qLo qHi (4604169/4194304:ℚ) (11592504527971,11592504527986) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (409865/4194304:ℚ) (250701912895,250701912904) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (3784439/4194304:ℚ) (8496070710042,8496070710054) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw141,pw142,pw143,pw142]⟩

private theorem check_01111111 : CornerCheck form profiles criticalQ box_01111111 :=
  cornerCheck_leaf box_01111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt34 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_0111111 : CornerCheck form profiles criticalQ box_0111111 :=
  cornerCheck_split box_0111111 true check_01111110 check_01111111

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_split box_011111 false check_0111110 check_0111111

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_split box_01111 true check_011110 check_011111

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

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

private def pw144 := cornerPower qLo qHi (2214325/16777216:ℚ) (403700702920,403700702932) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (22951499/16777216:ℚ) (16432338938775,16432338938833) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (10602933/16777216:ℚ) (4831997216466,4831997216493) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw144,pw145,pw144,pw146]⟩

private def pw147 := cornerPower qLo qHi (1779699/4194304:ℚ) (2569788046220,2569788046247) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (4511757/4194304:ℚ) (11225890425085,11225890425096) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (317453/4194304:ℚ) (167219912786,167219912793) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw147,pw148,pw149,pw147]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt38 pt6 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw150 := cornerPower qLo qHi (10822059/33554432:ℚ) (1663742220173,1663742220196) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (31120981/33554432:ℚ) (8875178454137,8875178454147) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (5955157/33554432:ℚ) (645535789303,645535789318) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (19210667/33554432:ℚ) (4131523982633,4131523982660) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (7863265/16777216:ℚ) (3008582480700,3008582480728) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (13108255/16777216:ℚ) (6762879055851,6762879055871) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (4719647/16777216:ℚ) (1339634134164,1339634134185) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw154,pw155,pw156,pw154]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt40 pt10 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw157 := cornerPower qLo qHi (28037527/67108864:ℚ) (2507468723075,2507468723101) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (47459945/67108864:ℚ) (5774816398325,5774816398349) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (22294121/67108864:ℚ) (1743626803104,1743626803127) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (36426135/67108864:ℚ) (3796676392295,3796676392322) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (16470999/33554432:ℚ) (3237420529739,3237420529767) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (21277737/33554432:ℚ) (4857979267647,4857979267673) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (12889129/33554432:ℚ) (2194857669611,2194857669636) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw161,pw162,pw163,pw161]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt42 pt14 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw164 := cornerPower qLo qHi (62468463/134217728:ℚ) (2975474217323,2975474217350) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (80137873/134217728:ℚ) (4415833250076,4415833250104) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (54972049/134217728:ℚ) (2429745709182,2429745709208) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (70857071/134217728:ℚ) (3633198319208,3633198319236) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw35,pw52,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (63957401/134217728:ℚ) (3088661657391,3088661657419) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (70260327/134217728:ℚ) (3584821130605,3584821130633) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (61871719/134217728:ℚ) (2930549464531,2930549464558) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (72346009/134217728:ℚ) (3754944362802,3754944362830) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw52,pw7,![pw168,pw169,pw170,pw171]⟩

private def pw172 := cornerPower qLo qHi (33686467/67108864:ℚ) (3354146405266,3354146405293) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (37616701/67108864:ℚ) (3995229424233,3995229424260) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (29228093/67108864:ℚ) (2678312059651,2678312059678) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw52,pw52,![pw172,pw173,pw174,pw172]⟩

private def gap17Cap : ℚ := pw69.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def pw175 := cornerPower qLo qHi (72277405/134217728:ℚ) (3749302313554,3749302313581) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (70328931/134217728:ℚ) (3590370578116,3590370578144) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (61940323/134217728:ℚ) (2935701348861,2935701348888) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (63888797/134217728:ℚ) (3083412233224,3083412233252) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw7,pw52,![pw175,pw176,pw177,pw178]⟩

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_leaf box_1001010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt46 pt17 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw179 := cornerPower qLo qHi (70788467/134217728:ℚ) (3627624519988,3627624520016) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (80206477/134217728:ℚ) (4421826356619,4421826356646) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (55040653/134217728:ℚ) (2434553502555,2434553502581) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (62399859/134217728:ℚ) (2970296667841,2970296667869) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw52,pw35,![pw179,pw180,pw181,pw182]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw70.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw70 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt43 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw183 := cornerPower qLo qHi (37846469/67108864:ℚ) (4033976959535,4033976959563) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (37651003/67108864:ℚ) (4001005265542,4001005265570) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (29262395/67108864:ℚ) (2683295716766,2683295716793) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (29457861/67108864:ℚ) (2711759705697,2711759705724) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw7,pw35,![pw183,pw184,pw185,pw186]⟩

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_leaf box_1001010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw187 := cornerPower qLo qHi (36357531/67108864:ℚ) (3785349270798,3785349270826) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (47528549/67108864:ℚ) (5788052586056,5788052586080) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (22362725/67108864:ℚ) (1752138617569,1752138617592) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (27968923/67108864:ℚ) (2497751252708,2497751252734) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw187,pw188,pw189,pw190]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt41 pt43 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw191 := cornerPower qLo qHi (77619533/134217728:ℚ) (4197921660250,4197921660278) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (90152627/134217728:ℚ) (5321922660533,5321922660558) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (48209587/134217728:ℚ) (1973351576834,1973351576858) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (52453709/134217728:ℚ) (2255703002340,2255703002365) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw52,pw15,![pw191,pw192,pw193,pw194]⟩

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt50 pt48 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw195 := cornerPower qLo qHi (20631001/33554432:ℚ) (4626036109765,4626036109791) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (21312039/33554432:ℚ) (4870397887567,4870397887594) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (12923431/33554432:ℚ) (2204122959643,2204122959669) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (12242393/33554432:ℚ) (2022883883988,2022883884013) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw195,pw196,pw197,pw198]⟩

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_leaf box_100101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt51 pt49 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw199 := cornerPower qLo qHi (19142063/33554432:ℚ) (4108163479880,4108163479907) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (31189585/33554432:ℚ) (8906207761637,8906207761647) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (6023761/33554432:ℚ) (657362230646,657362230661) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (10753455/33554432:ℚ) (1647056771858,1647056771881) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw199,pw200,pw201,pw202]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt39 pt41 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw203 := cornerPower qLo qHi (43188597/67108864:ℚ) (4973029937371,4973029937398) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (57474699/67108864:ℚ) (7822165145192,7822165145208) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (15531659/67108864:ℚ) (983236516013,983236516032) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (18022773/67108864:ℚ) (1244665194948,1244665194969) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw203,pw204,pw205,pw206]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt53 pt50 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def pw207 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (4971633/8388608:ℚ) (4364264273021,4364264273048) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (6562703/8388608:ℚ) (6776909173555,6776909173576) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (2368399/8388608:ℚ) (1347358204959,1347358204980) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (2874481/8388608:ℚ) (1831410358576,1831410358600) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw35,pw207,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (44677535/67108864:ℚ) (5247493295147,5247493295172) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (47597153/67108864:ℚ) (5801299954495,5801299954520) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (22431329/67108864:ℚ) (1760665720542,1760665720565) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (19511711/67108864:ℚ) (1411536568197,1411536568218) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw7,pw207,![pw212,pw213,pw214,pw215]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw36.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_leaf box_10011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt55 pt52 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw216 := cornerPower qLo qHi (84450599/134217728:ℚ) (4798375319154,4798375319180) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (100098777/134217728:ℚ) (6282112577348,6282112577370) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (41378521/134217728:ℚ) (1548919389061,1548919389084) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (42507559/134217728:ℚ) (1616437563265,1616437563288) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw52,pw207,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (91281665/134217728:ℚ) (5427946339930,5427946339956) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (110044927/134217728:ℚ) (7299835302175,7299835302193) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (34547455/134217728:ℚ) (1163678183248,1163678183267) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (32561409/134217728:ℚ) (1059446320277,1059446320296) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw224.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw224 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111110 : CornerCheck form profiles criticalQ box_100111110 :=
  cornerCheck_leaf box_100111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt54 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def pw225 := cornerPower qLo qHi (12023267/16777216:ℚ) (5897392594873,5897392594896) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (13142557/16777216:ℚ) (6790950019589,6790950019610) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (4753949/16777216:ℚ) (1355098652949,1355098652970) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (3634659/16777216:ℚ) (885480077198,885480077216) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw225,pw226,pw227,pw228]⟩

private theorem check_100111111 : CornerCheck form profiles criticalQ box_100111111 :=
  cornerCheck_leaf box_100111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt58 pt56 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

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

private def pw229 := cornerPower qLo qHi (2814929/8388608:ℚ) (1771638835787,1771638835811) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (13962287/8388608:ℚ) (22423291341670,22423291341795) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw229,pw230,pw229,pw229]⟩

private def pw231 := cornerPower qLo qHi (10534329/16777216:ℚ) (4782538174958,4782538174985) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (23020103/16777216:ℚ) (16510256637767,16510256637825) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (2145721/16777216:ℚ) (384057332468,384057332479) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw231,pw232,pw233,pw233]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt60 pt39 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw234 := cornerPower qLo qHi (25973129/33554432:ℚ) (6663640585623,6663640585644) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (41135735/33554432:ℚ) (13810857168388,13810857168421) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (807305/33554432:ℚ) (27189535317,27189535321) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw234,pw235,pw236,pw236]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt61 pt53 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw237 := cornerPower qLo qHi (5639399/8388608:ℚ) (5329199757996,5329199758021) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (9040665/8388608:ℚ) (11259727658169,11259727658181) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (652057/8388608:ℚ) (174435841617,174435841624) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (1445095/8388608:ℚ) (615766334465,615766334480) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw15,pw124,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (50019663/67108864:ℚ) (6276199961754,6276199961777) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (67420849/67108864:ℚ) (10073784062001,10073784062004) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (8700593/67108864:ℚ) (392438929203,392438929215) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (8076623/67108864:ℚ) (348776818842,348776818853) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw35,pw124,![pw241,pw242,pw243,pw244]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt63 pt54 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half true false

private def pw245 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (23302065/33554432:ℚ) (5610641230756,5610641230781) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (31223887/33554432:ℚ) (8921737399013,8921737399023) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (6058063/33554432:ℚ) (663305119472,663305119487) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (6524849/33554432:ℚ) (746117589430,746117589446) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw35,pw245,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower qLo qHi (51508601/67108864:ℚ) (6574876476338,6574876476359) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (57543303/67108864:ℚ) (7836968845111,7836968845126) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (15600263/67108864:ℚ) (990128891737,990128891755) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (9565561/67108864:ℚ) (456049161857,456049161870) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw7,pw245,![pw250,pw251,pw252,pw253]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_leaf box_10111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt65 pt59 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_10111011 : RayRectangle := box_1011101.half true true

private def pw254 := cornerPower qLo qHi (27462067/33554432:ℚ) (7279169667990,7279169668009) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (31258189/33554432:ℚ) (8937277019398,8937277019407) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (6092365/33554432:ℚ) (669267724913,669267724928) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (2296243/33554432:ℚ) (142542175691,142542175698) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw7,pw124,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap22Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw258.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw258 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_leaf box_10111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt64 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 true check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw259 := cornerPower qLo qHi (56850729/67108864:ℚ) (7687996918293,7687996918309) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (77366999/67108864:ℚ) (12528885142608,12528885142630) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (1869527/67108864:ℚ) (34301017448,34301017452) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw259,pw260,pw261,pw261]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt62 pt64 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def pw262 := cornerPower qLo qHi (964925/1048576:ℚ) (8765421036685,8765421036695) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (1132227/1048576:ℚ) (11293602462285,11293602462297) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (83651/1048576:ℚ) (181763664041,181763664049) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw262,pw263,pw264,pw264]⟩

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_leaf box_1011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt68 pt67 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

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

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def pw265 := cornerPower qLo qHi (73766343/134217728:ℚ) (3872455319754,3872455319782) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (60451385/134217728:ℚ) (2824640880498,2824640880526) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (68839993/134217728:ℚ) (3470642693842,3470642693870) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (65377735/134217728:ℚ) (3198080521518,3198080521546) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw52,pw7,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (19295469/33554432:ℚ) (4160467608610,4160467608637) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (16356115/33554432:ℚ) (3201703940786,3201703940813) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (15101165/33554432:ℚ) (2821181270972,2821181270999) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw52,pw52,![pw269,pw270,pw270,pw271]⟩

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_leaf box_1100000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt47 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw272 := cornerPower qLo qHi (82086347/134217728:ℚ) (4587211515473,4587211515500) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (60519989/134217728:ℚ) (2829723288449,2829723288476) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (68908597/134217728:ℚ) (3476126272391,3476126272419) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (56920523/134217728:ℚ) (2567653897070,2567653897096) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw35,pw52,![pw272,pw273,pw274,pw275]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt71 pt27 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def pw276 := cornerPower qLo qHi (80597409/134217728:ℚ) (4456034595641,4456034595668) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (70397535/134217728:ℚ) (3595923193131,3595923193159) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (62008927/134217728:ℚ) (2940856572147,2940856572175) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (55431585/134217728:ℚ) (2462017031041,2462017031068) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw52,pw35,![pw276,pw277,pw278,pw279]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt49 pt71 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw280 := cornerPower qLo qHi (10687735/16777216:ℚ) (4893393116014,4893393116040) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (8186633/16777216:ℚ) (3207026770958,3207026770985) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (6493431/16777216:ℚ) (2221294178638,2221294178664) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw280,pw281,pw281,pw282]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt73 pt72 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw283 := cornerPower qLo qHi (47655411/67108864:ℚ) (5812558293637,5812558293661) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (27842061/67108864:ℚ) (2479818494659,2479818494685) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (36230669/67108864:ℚ) (3764436168638,3764436168665) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (22489587/67108864:ℚ) (1767918861592,1767918861616) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw283,pw284,pw285,pw286]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt74 pt28 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw287 := cornerPower qLo qHi (87428475/134217728:ℚ) (5069302035008,5069302035034) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (80343685/134217728:ℚ) (4433821566722,4433821566749) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (55177861/134217728:ℚ) (2444179607577,2444179607603) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (45485435/134217728:ℚ) (1799561264831,1799561264855) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw52,pw15,![pw287,pw288,pw289,pw290]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt52 pt73 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw291 := cornerPower qLo qHi (46166473/67108864:ℚ) (5527360428992,5527360429017) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (37719607/67108864:ℚ) (4012566183832,4012566183860) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (29330999/67108864:ℚ) (2693273284815,2693273284842) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (21000649/67108864:ℚ) (1586030936226,1586030936249) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw291,pw292,pw293,pw294]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt76 pt74 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw295 := cornerPower qLo qHi (1595967/2097152:ℚ) (6486552459991,6486552460013) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (1025473/2097152:ℚ) (3217682217551,3217682217578) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (547391/2097152:ℚ) (1189707633831,1189707633851) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw295,pw296,pw296,pw297]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt77 pt75 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw298 := cornerPower qLo qHi (57464353/67108864:ℚ) (7819933532235,7819933532251) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (18033119/67108864:ℚ) (1245797843839,1245797843860) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (43198943/67108864:ℚ) (4974918249880,4974918249906) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (15521313/67108864:ℚ) (982198636382,982198636400) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw298,pw299,pw300,pw301]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt75 pt29 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw302 := cornerPower qLo qHi (30439943/33554432:ℚ) (8569322481041,8569322481053) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (11503097/33554432:ℚ) (1832716483882,1832716483906) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (19891705/33554432:ℚ) (4366063750836,4366063750864) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (5274119/33554432:ℚ) (532505609003,532505609017) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw302,pw303,pw304,pw305]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw306 := cornerPower qLo qHi (94259541/134217728:ℚ) (5711270426065,5711270426089) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (90289835/134217728:ℚ) (5334766114614,5334766114640) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (48346795/134217728:ℚ) (1982260612667,1982260612691) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (35539285/134217728:ℚ) (1217071923969,1217071923989) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw52,pw207,![pw306,pw307,pw308,pw309]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt56 pt76 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw310 := cornerPower qLo qHi (24791003/33554432:ℚ) (6189384977547,6189384977570) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (21346341/33554432:ℚ) (4882828205185,4882828205212) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (12957733/33554432:ℚ) (2213402646484,2213402646509) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (8013787/33554432:ℚ) (1033457563923,1033457563942) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw35,pw207,![pw310,pw311,pw312,pw313]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt81 pt77 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def pw314 := cornerPower qLo qHi (101090607/134217728:ℚ) (6381056300796,6381056300818) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (100235985/134217728:ℚ) (6295766247748,6295766247771) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (41515729/134217728:ℚ) (1557067802938,1557067802960) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (25593135/134217728:ℚ) (723309303157,723309303173) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw314,pw315,pw316,pw317]⟩

private theorem check_110010010 : CornerCheck form profiles criticalQ box_110010010 :=
  cornerCheck_leaf box_110010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt59 pt81 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw318 := cornerPower qLo qHi (52997539/67108864:ℚ) (6878646840301,6878646840321) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (47665757/67108864:ℚ) (5814558496951,5814558496975) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (22499933/67108864:ℚ) (1769208092599,1769208092623) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (11054499/67108864:ℚ) (573578240319,573578240333) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw318,pw319,pw320,pw321]⟩

private theorem check_110010011 : CornerCheck form profiles criticalQ box_110010011 :=
  cornerCheck_leaf box_110010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt83 pt82 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw322 := cornerPower qLo qHi (54486477/67108864:ℚ) (7187451151185,7187451151204) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (37788211/67108864:ℚ) (4024139408603,4024139408631) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (29399603/67108864:ℚ) (2703264513556,2703264513583) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (12543437/67108864:ℚ) (700763427473,700763427489) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw15,pw207,![pw322,pw323,pw324,pw325]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt82 pt78 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw326 := cornerPower qLo qHi (28951005/33554432:ℚ) (7914540417965,7914540417981) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (21380643/33554432:ℚ) (4895270212696,4895270212723) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (12992035/33554432:ℚ) (2222696714302,2222696714328) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (3785181/33554432:ℚ) (314767076951,314767076961) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw326,pw327,pw328,pw329]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt84 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw330 := cornerPower qLo qHi (64295419/67108864:ℚ) (9343722355649,9343722355656) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (27979269/67108864:ℚ) (2499215828630,2499215828656) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (36367877/67108864:ℚ) (3787056686155,3787056686183) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (5575163/67108864:ℚ) (193826272927,193826272935) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw3,pw207,![pw330,pw331,pw332,pw333]⟩

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_leaf box_1100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt85 pt80 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def pw334 := cornerPower qLo qHi (8463869/8388608:ℚ) (10142572512474,10142572512478) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (4119043/8388608:ℚ) (3239032216119,3239032216146) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (75261/8388608:ℚ) (5693662222,5693662226) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw334,pw335,pw335,pw336]⟩

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_leaf box_1100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt86 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def pw337 := cornerPower qLo qHi (67273295/67108864:ℚ) (10038862775948,10038862775951) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (8224177/67108864:ℚ) (358929866434,358929866445) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (50167217/67108864:ℚ) (6305569720741,6305569720763) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (8553039/67108864:ℚ) (381942815074,381942815085) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw124,pw35,![pw337,pw338,pw339,pw340]⟩

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt79 pt34 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half false true

private def box_11010010 : RayRectangle := box_1101001.half true false

private def pw341 := cornerPower qLo qHi (131131057/134217728:ℚ) (9637958015188,9637958015194) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (11475279/134217728:ℚ) (202855199188,202855199196) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (103749967/134217728:ℚ) (6649154998139,6649154998160) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (22079153/134217728:ℚ) (572351528225,572351528239) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw124,pw52,![pw341,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (150748941/134217728:ℚ) (12021328409995,12021328410013) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (8142605/134217728:ℚ) (117767894734,117767894741) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (117686515/134217728:ℚ) (8119425467458,8119425467473) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw0,pw52,![pw345,pw346,pw347,pw346]⟩

private theorem check_11010010 : CornerCheck form profiles criticalQ box_11010010 :=
  cornerCheck_leaf box_11010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt90 pt37 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_11010011 : RayRectangle := box_1101001.half true true

private def pw348 := cornerPower qLo qHi (77082237/67108864:ℚ) (12455873909554,12455873909575) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (1584765/67108864:ℚ) (26397281501,26397281505) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (57135491/67108864:ℚ) (7749121167018,7749121167034) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw0,pw35,![pw348,pw349,pw350,pw349]⟩

private theorem check_11010011 : CornerCheck form profiles criticalQ box_11010011 :=
  cornerCheck_leaf box_11010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt89 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_split box_1101001 true check_11010010 check_11010011

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw351 := cornerPower qLo qHi (17672207/16777216:ℚ) (10858604633612,10858604633621) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (3299313/16777216:ℚ) (759533138593,759533138609) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (11687921/16777216:ℚ) (5638822456572,5638822456596) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (894991/16777216:ℚ) (96050424089,96050424095) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw124,pw15,![pw351,pw352,pw353,pw354]⟩

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_leaf box_1101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt80 pt89 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw355 := cornerPower qLo qHi (40248885/33554432:ℚ) (13341919545778,13341919545807) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (1694155/33554432:ℚ) (88029002485,88029002491) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (26859979/33554432:ℚ) (7027850767689,7027850767709) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw355,pw356,pw357,pw356]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt93 pt92 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw358 := cornerPower qLo qHi (38759947/33554432:ℚ) (12568151429652,12568151429674) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (11571701/33554432:ℚ) (1850070708374,1850070708398) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (19960309/33554432:ℚ) (4389954190906,4389954190934) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (3183093/33554432:ℚ) (239188868292,239188868301) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw124,pw3,![pw358,pw359,pw360,pw361]⟩

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_leaf box_110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt88 pt93 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def pw362 := cornerPower qLo qHi (21832209/16777216:ℚ) (15180444870237,15180444870282) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (3333615/16777216:ℚ) (772087030167,772087030183) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (11722223/16777216:ℚ) (5665074436681,5665074436705) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw362,pw363,pw364,pw363]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt95 pt94 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def pw365 := cornerPower qLo qHi (3525817/4194304:ℚ) (7594402485643,7594402485660) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (3289927/4194304:ℚ) (6805001588141,6805001588161) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (1192775/4194304:ℚ) (1362855453586,1362855453607) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (380089/4194304:ℚ) (222454582567,222454582576) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw35,pw245,![pw365,pw366,pw367,pw368]⟩

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_leaf box_11100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt66 pt84 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def pw369 := cornerPower qLo qHi (59828605/67108864:ℚ) (8335973366105,8335973366118) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (57611907/67108864:ℚ) (7851782872749,7851782872765) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (15668867/67108864:ℚ) (997039020560,997039020578) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (1108349/67108864:ℚ) (14977282182,14977282186) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw35,pw124,![pw369,pw370,pw371,pw372]⟩

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_leaf box_11100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt67 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw373 := cornerPower qLo qHi (16183269/16777216:ℚ) (9444730347351,9444730347358) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (13176859/16777216:ℚ) (6819063873407,6819063873427) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (4788251/16777216:ℚ) (1370628582447,1370628582468) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (593947/16777216:ℚ) (50149137585,50149137590) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw15,pw124,![pw373,pw374,pw375,pw376]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt98 pt86 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw377 := cornerPower qLo qHi (66659671/67108864:ℚ) (9894118464234,9894118464237) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (67558057/67108864:ℚ) (10106296923963,10106296923966) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (8837801/67108864:ℚ) (402293004348,402293004359) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw377,pw378,pw379,pw379]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_leaf box_1110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt69 pt98 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw380 := cornerPower qLo qHi (35782071/33554432:ℚ) (11072486256401,11072486256411) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (31326793/33554432:ℚ) (8968386191006,8968386191016) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (6160969/33554432:ℚ) (681251901407,681251901422) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw380,pw381,pw382,pw382]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt100 pt99 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw383 := cornerPower qLo qHi (37271009/33554432:ℚ) (11811579679449,11811579679466) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (21449247/33554432:ℚ) (4920189266263,4920189266289) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (13060639/33554432:ℚ) (2241327929849,2241327929875) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (4672031/33554432:ℚ) (439425332309,439425332321) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw3,pw124,![pw383,pw384,pw385,pw386]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_leaf box_111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt99 pt88 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw387 := cornerPower qLo qHi (20343271/16777216:ℚ) (13572591235879,13572591235910) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (13211161/16777216:ℚ) (6847220570928,6847220570948) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (4822553/16777216:ℚ) (1386223727766,1386223727787) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw387,pw388,pw389,pw389]⟩

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_leaf box_111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt101 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw390 := cornerPower qLo qHi (47079951/33554432:ℚ) (17105113868478,17105113868543) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (11640305/33554432:ℚ) (1867485222210,1867485222234) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (20028913/33554432:ℚ) (4413892711768,4413892711795) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw0,pw124,![pw390,pw391,pw392,pw391]⟩

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_leaf box_11110 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt102 pt96 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def pw393 := cornerPower qLo qHi (12623871/8388608:ℚ) (19113272003299,19113272003386) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (4153345/8388608:ℚ) (3281888319630,3281888319657) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw393,pw394,pw394,pw394]⟩

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_leaf box_11111 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt103 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(159888783/500000000:ℚ), (170066439/500000000:ℚ), (85022389/250000000:ℚ)], ![(63955579/200000000:ℚ), (34001577/100000000:ℚ), (68041267/200000000:ℚ)], ![(279709439/1000000000:ℚ), (71859861/200000000:ℚ), (45123907/125000000:ℚ)], ![(27958681/100000000:ℚ), (178765681/500000000:ℚ), (90720457/250000000:ℚ)], ![(53029093/200000000:ℚ), (181787819/500000000:ℚ), (371278897/1000000000:ℚ)], ![(281639877/1000000000:ℚ), (362405633/1000000000:ℚ), (35595449/100000000:ℚ)], ![(140509787/500000000:ℚ), (356335207/1000000000:ℚ), (362645219/1000000000:ℚ)], ![(132833701/500000000:ℚ), (356991957/1000000000:ℚ), (377340641/1000000000:ℚ)], ![(249761347/1000000000:ℚ), (187460069/500000000:ℚ), (75063703/200000000:ℚ)], ![(249761347/1000000000:ℚ), (46224297/125000000:ℚ), (380444277/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 10) :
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

end HlawkaCompactBox1000Chart2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaCompactBox1001Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(488303/1048576:ℚ), (7/2097152:ℚ), (-11/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(28580247/100000000:ℚ), (71419753/200000000:ℚ), (71419753/200000000:ℚ)],
  cornerProfileOf 2 ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(28580247/100000000:ℚ), (178549409/500000000:ℚ), (44637339/125000000:ℚ)],
  cornerProfileOf 2 ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(264762939/1000000000:ℚ), (91497353/250000000:ℚ), (369247649/1000000000:ℚ)],
  cornerProfileOf 2 ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(264960631/1000000000:ℚ), (182807741/500000000:ℚ), (369423887/1000000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)] ![(244764653/1000000000:ℚ), (188608761/500000000:ℚ), (15120713/40000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)] ![(48727773/200000000:ℚ), (188073549/500000000:ℚ), (380214037/1000000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)] ![(99315483/500000000:ℚ), (400684517/1000000000:ℚ), (400684517/1000000000:ℚ)],
  cornerProfileOf 2 ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)] ![(99315483/500000000:ℚ), (200342257/500000000:ℚ), (10017113/25000000:ℚ)]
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

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (2241067/8388608:ℚ) (1234365930455,1234365930476) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (14536149/8388608:ℚ) (23901480339264,23901480339407) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (71961/4194304:ℚ) (15909235272,15909235276) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2169113/4194304:ℚ) (3516430521971,3516430521999) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (6219495/4194304:ℚ) (18671512736508,18671512736589) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (25/8388608:ℚ) (17452,17455) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (8388583/8388608:ℚ) (9999952764476,9999952764479) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (8388633/8388608:ℚ) (10000047235603,10000047235606) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1048585/4194304:ℚ) (1111126226527,1111126226547) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1048567/4194304:ℚ) (1111095995767,1111095995786) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (3145719/4194304:ℚ) (6338329585447,6338329585470) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (3145737/4194304:ℚ) (6338387069465,6338387069488) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := pw3.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_leaf box_000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw17 := cornerPower qLo qHi (1953223/8388608:ℚ) (992697419100,992697419119) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (6435385/8388608:ℚ) (6569713958352,6569713958374) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (10341831/8388608:ℚ) (13934296133374,13934296133408) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (61039/524288:ℚ) (330905852510,330905852521) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (201105/524288:ℚ) (2189891169079,2189891169105) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (585327/524288:ℚ) (11907116451810,11907116451827) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (3073769/8388608:ℚ) (2036698540139,2036698540163) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (5314839/8388608:ℚ) (4851329467550,4851329467577) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1120535/8388608:ℚ) (411456183139,411456183150) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (7268073/8388608:ℚ) (7967157507011,7967157507026) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw23,pw24,pw25,pw26]⟩

private def gap2Cap : ℚ := pw15.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw27 := cornerPower qLo qHi (4050393/16777216:ℚ) (1051296249336,1051296249355) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (8532519/16777216:ℚ) (3424423272058,3424423272085) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (4338215/16777216:ℚ) (1172138796682,1172138796702) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (16633305/16777216:ℚ) (9864387149691,9864387149695) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (6291485/16777216:ℚ) (2112801544686,2112801544712) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (6291427/16777216:ℚ) (2112770673640,2112770673665) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (10485731/16777216:ℚ) (4747615927131,4747615927158) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (10485789/16777216:ℚ) (4747657549285,4747657549312) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw36.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw37 := cornerPower qLo qHi (5170939/16777216:ℚ) (1548266278182,1548266278205) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (7411973/16777216:ℚ) (2739538369890,2739538369917) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (13559547/16777216:ℚ) (7135608993739,7135608993758) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw37,pw38,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (1817021/4194304:ℚ) (2655725539520,2655725539546) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (2377283/4194304:ℚ) (4066132251522,4066132251549) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (1328707/4194304:ℚ) (1617104517815,1617104517838) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (2865597/4194304:ℚ) (5467341615077,5467341615102) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw40,pw41,pw42,pw43]⟩

private def gap4Cap : ℚ := pw35.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw44 := cornerPower qLo qHi (12439023/33554432:ℚ) (2074621249672,2074621249697) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (16921105/33554432:ℚ) (3378758046362,3378758046390) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (12726801/33554432:ℚ) (2151207120878,2151207120903) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (25021935/33554432:ℚ) (6281014752714,6281014752737) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (14680115/33554432:ℚ) (2697528708306,2697528708333) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (14680013/33554432:ℚ) (2697499001572,2697499001599) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (18874317/33554432:ℚ) (4017461423087,4017461423115) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (18874419/33554432:ℚ) (4017495834327,4017495834354) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw35,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw53.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw53 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt11 pt8 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def pw54 := cornerPower qLo qHi (4194315/8388608:ℚ) (3333347189107,3333347189134) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (4194293/8388608:ℚ) (3333319477576,3333319477604) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw54,pw55,pw55,pw54]⟩

private def gap6Cap : ℚ := pw52.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_leaf box_0011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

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

private def pw56 := cornerPower qLo qHi (2241117/8388608:ℚ) (1234409580121,1234409580141) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (14536099/8388608:ℚ) (23901350033391,23901350033534) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw56,pw56,pw57,pw56]⟩

private def pw58 := cornerPower qLo qHi (2169131/4194304:ℚ) (3516476772043,3516476772071) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (71979/4194304:ℚ) (15915543035,15915543039) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (6219477/4194304:ℚ) (18671427088846,18671427088927) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw58,pw59,pw60,pw59]⟩

private def gap7Cap : ℚ := pw3.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_leaf box_010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw61 := cornerPower qLo qHi (804429/2097152:ℚ) (2189930002227,2189930002252) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (244147/2097152:ℚ) (330886519750,330886519761) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (2341299/2097152:ℚ) (11907043906546,11907043906563) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw61,pw62,pw63,pw61]⟩

private def pw64 := cornerPower qLo qHi (8532577/16777216:ℚ) (3424460166252,3424460166279) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (4050335/16777216:ℚ) (1051272389189,1051272389208) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (16633247/16777216:ℚ) (9864332631919,9864332631923) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (4338273/16777216:ℚ) (1172163634683,1172163634703) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw64,pw65,pw66,pw67]⟩

private def gap8Cap : ℚ := pw15.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw68 := cornerPower qLo qHi (7412031/16777216:ℚ) (2739572347399,2739572347426) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (5170881/16777216:ℚ) (1548238753532,1548238753555) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (13559489/16777216:ℚ) (7135560617477,7135560617496) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw68,pw69,pw70,pw68]⟩

private def pw71 := cornerPower qLo qHi (16921207/33554432:ℚ) (3378790327460,3378790327488) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (12438921/33554432:ℚ) (2074594286519,2074594286544) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (25021833/33554432:ℚ) (6280974171264,6280974171286) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (12726903/33554432:ℚ) (2151234447324,2151234447349) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw71,pw72,pw73,pw74]⟩

private def gap9Cap : ℚ := pw35.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt12 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def pw75 := cornerPower qLo qHi (1188647/2097152:ℚ) (4066162071881,4066162071909) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (908505/2097152:ℚ) (2655700057482,2655700057509) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1432793/2097152:ℚ) (5467308351244,5467308351270) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (664359/2097152:ℚ) (1617125736653,1617125736676) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw75,pw76,pw77,pw78]⟩

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_leaf box_0110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt13 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw79 := cornerPower qLo qHi (5314861/8388608:ℚ) (4851361295807,4851361295834) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (3073747/8388608:ℚ) (2036675435654,2036675435679) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (7268051/8388608:ℚ) (7967119283955,7967119283970) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (1120557/8388608:ℚ) (411468987040,411468987052) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw79,pw80,pw81,pw82]⟩

private def gap10Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw36.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw83 := cornerPower qLo qHi (10773669/16777216:ℚ) (4955899940929,4955899940956) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1809243/16777216:ℚ) (293081106967,293081106977) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (22780763/16777216:ℚ) (16239015062931,16239015062987) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw83,pw84,pw85,pw84]⟩

private def gap11Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt17 pt15 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw86 := cornerPower qLo qHi (6435407/8388608:ℚ) (6569749555405,6569749555426) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (1953201/8388608:ℚ) (992679697404,992679697422) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (10341809/8388608:ℚ) (13934249151645,13934249151679) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw86,pw87,pw88,pw87]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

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

private def pw89 := cornerPower qLo qHi (6003591/16777216:ℚ) (1961630888046,1961630888070) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (14967929/16777216:ℚ) (8345495757779,8345495757792) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (18586503/16777216:ℚ) (11762391478086,11762391478102) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw89,pw90,pw89,pw91]⟩

private def pw92 := cornerPower qLo qHi (8244683/16777216:ℚ) (3243144244635,3243144244663) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (12726837/16777216:ℚ) (6453650296479,6453650296501) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (143925/16777216:ℚ) (5303253627,5303253630) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (12438987/16777216:ℚ) (6223835199755,6223835199778) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw92,pw93,pw94,pw95]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt24 pt6 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw96 := cornerPower qLo qHi (63287/131072:ℚ) (3153857894300,3153857894328) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (133321/131072:ℚ) (10273317524133,10273317524138) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (128823/131072:ℚ) (9729412159612,9729412159617) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw96,pw97,pw96,pw98]⟩

private def pw99 := cornerPower qLo qHi (2585457/4194304:ℚ) (4644763242265,4644763242292) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (3705999/4194304:ℚ) (8218659046052,8218659046066) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (488305/4194304:ℚ) (330898334165,330898334176) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw99,pw100,pw101,pw99]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw102 := cornerPower qLo qHi (9365229/16777216:ℚ) (3969036802124,3969036802152) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (11606291/16777216:ℚ) (5576530635529,5576530635554) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (3217683/16777216:ℚ) (729964801721,729964801736) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw102,pw103,pw104,pw102]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt25 pt10 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw105 := cornerPower qLo qHi (16633313/33554432:ℚ) (3288131556462,3288131556490) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (21115423/33554432:ℚ) (4799374343723,4799374343750) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (8532511/33554432:ℚ) (1141472727737,1141472727757) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (20827617/33554432:ℚ) (4696106387832,4696106387859) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (7828357/16777216:ℚ) (2987440856334,2987440856361) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (8948859/16777216:ℚ) (3693013965338,3693013965366) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (6851707/16777216:ℚ) (2418658874328,2418658874354) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (9925509/16777216:ℚ) (4351917780082,4351917780110) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw35,pw7,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (17753859/33554432:ℚ) (3646076894466,3646076894494) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (19994877/33554432:ℚ) (4402010263318,4402010263346) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (11606269/33554432:ℚ) (1858837960591,1858837960615) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw113,pw114,pw115,pw113]⟩

private def gap12Cap : ℚ := pw52.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def pw116 := cornerPower qLo qHi (18874405/33554432:ℚ) (4017491111209,4017491111237) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (18874331/33554432:ℚ) (4017466146192,4017466146220) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (14680027/33554432:ℚ) (2697503078960,2697503078987) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (14680101/33554432:ℚ) (2697524630904,2697524630931) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw7,pw35,![pw116,pw117,pw118,pw119]⟩

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_leaf box_10010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt13 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw120 := cornerPower qLo qHi (4962751/8388608:ℚ) (4351912915508,4351912915535) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (5523009/8388608:ℚ) (5155928426489,5155928426515) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (2377281/8388608:ℚ) (1355375609881,1355375609902) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (3914175/8388608:ℚ) (2987436622385,2987436622412) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw120,pw121,pw122,pw123]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw53.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw53 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt28 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw124 := cornerPower qLo qHi (4578533/8388608:ℚ) (3830122212388,3830122212416) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (4858651/8388608:ℚ) (4208116878258,4208116878285) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (3285787/8388608:ℚ) (2263811346358,2263811346383) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (4054245/8388608:ℚ) (3158644018709,3158644018736) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw52,pw35,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (20411277/33554432:ℚ) (4548191549536,4548191549563) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (21531763/33554432:ℚ) (4950223395504,4950223395531) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (11046003/33554432:ℚ) (1718639109780,1718639109804) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (14119821/33554432:ℚ) (2536178324215,2536178324242) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw52,pw15,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw133 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw133.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw133 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw134 := cornerPower qLo qHi (10485775/16777216:ℚ) (4747647502546,4747647502573) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (10485745/16777216:ℚ) (4747625973845,4747625973872) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (6291441/16777216:ℚ) (2112778125257,2112778125282) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (6291471/16777216:ℚ) (2112794093039,2112794093064) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw134,pw135,pw136,pw137]⟩

private def gap15Cap : ℚ := pw132.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw132 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_leaf box_100101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt35 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw138 := cornerPower qLo qHi (5731187/8388608:ℚ) (5467331031122,5467331031147) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (6851725/8388608:ℚ) (7256006835648,7256006835666) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (560269/8388608:ℚ) (137152643038,137152643045) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (3634035/8388608:ℚ) (2655717431589,2655717431616) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw138,pw139,pw140,pw141]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt27 pt28 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw142 := cornerPower qLo qHi (12022647/16777216:ℚ) (5896910600820,5896910600844) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (13143177/16777216:ℚ) (6791457789940,6791457789960) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2657417/16777216:ℚ) (539035803761,539035803775) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (5731191/16777216:ℚ) (1822445693030,1822445693054) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw142,pw143,pw144,pw145]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt37 pt33 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw146 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (21948149/33554432:ℚ) (5102805396304,5102805396331) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (24189195/33554432:ℚ) (5952942603295,5952942603318) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (7411979/33554432:ℚ) (913180628264,913180628282) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (13559541/33554432:ℚ) (2378534663096,2378534663122) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw35,pw146,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (11254211/16777216:ℚ) (5310798537036,5310798537061) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (11814461/16777216:ℚ) (5735888869092,5735888869116) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (4474429/16777216:ℚ) (1231004437084,1231004437104) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (6011331/16777216:ℚ) (1965640753930,1965640753954) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw52,pw146,![pw151,pw152,pw153,pw154]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw36.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt39 pt35 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def pw155 := cornerPower qLo qHi (23068695/33554432:ℚ) (5521842587134,5521842587159) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (23068649/33554432:ℚ) (5521825135441,5521825135466) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (10485737/33554432:ℚ) (1582540077620,1582540077643) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (10485783/33554432:ℚ) (1582551081178,1582551081201) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw7,pw146,![pw155,pw156,pw157,pw158]⟩

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_leaf box_100111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt40 pt36 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw159 := cornerPower qLo qHi (24605567/33554432:ℚ) (6116167580782,6116167580805) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (25726081/33554432:ℚ) (6563461712772,6563461712794) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (6851713/33554432:ℚ) (806220743762,806220743778) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (9925503/33554432:ℚ) (1450637870148,1450637870169) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap17Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw163.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw163 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111110 : CornerCheck form profiles criticalQ box_100111110 :=
  cornerCheck_leaf box_100111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt38 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def pw164 := cornerPower qLo qHi (1572865/2097152:ℚ) (6338364714546,6338364714569) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (1572863/2097152:ℚ) (6338351940320,6338351940343) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (524287/2097152:ℚ) (1111107752137,1111107752157) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (524289/2097152:ℚ) (1111114470084,1111114470104) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw164,pw165,pw166,pw167]⟩

private theorem check_100111111 : CornerCheck form profiles criticalQ box_100111111 :=
  cornerCheck_leaf box_100111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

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

private def pw168 := cornerPower qLo qHi (6147513/8388608:ℚ) (6110056237740,6110056237764) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (10629703/8388608:ℚ) (14554042655305,14554042655345) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw168,pw169,pw168,pw168]⟩

private def pw170 := cornerPower qLo qHi (7268059/8388608:ℚ) (7967133183240,7967133183255) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (9509157/8388608:ℚ) (12198447584684,12198447584704) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (3073755/8388608:ℚ) (2036683837273,2036683837298) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw170,pw171,pw172,pw172]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt44 pt27 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def pw173 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (12438973/16777216:ℚ) (6223824097277,6223824097299) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (16921155/16777216:ℚ) (10136321611253,10136321611256) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (4050365/16777216:ℚ) (1051284730619,1051284730638) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (8244669/16777216:ℚ) (3243135516145,3243135516173) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw173,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (13559519/16777216:ℚ) (7135585639666,7135585639686) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (15800609/16777216:ℚ) (9093225396210,9093225396219) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (976607/16777216:ℚ) (110298907699,110298907705) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (5170911/16777216:ℚ) (1548252990398,1548252990420) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw15,pw173,![pw178,pw179,pw180,pw181]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101100 : CornerCheck form profiles criticalQ box_101100 :=
  cornerCheck_leaf box_101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt46 pt37 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_101101 : RayRectangle := box_10110.half true true

private def pw182 := cornerPower qLo qHi (1957083/2097152:ℚ) (8962277205299,8962277205309) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (2237221/2097152:ℚ) (11079090952213,11079090952223) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (384219/2097152:ℚ) (678893562220,678893562236) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw182,pw183,pw184,pw184]⟩

private def pw185 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw185.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw185 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101101 : CornerCheck form profiles criticalQ box_101101 :=
  cornerCheck_leaf box_101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt45 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw186 := cornerPower qLo qHi (882487/1048576:ℚ) (7608510204786,7608510204803) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (952521/1048576:ℚ) (8587502539858,8587502539870) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (35017/1048576:ℚ) (45717935674,45717935679) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (227127/1048576:ℚ) (885237985587,885237985604) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw35,pw173,![pw186,pw187,pw188,pw189]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt47 pt38 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half true false

private def pw190 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (26142439/33554432:ℚ) (6732619345329,6732619345350) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (28383513/33554432:ℚ) (7670064036747,7670064036764) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (3217689/33554432:ℚ) (243322319703,243322319712) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (9365223/33554432:ℚ) (1323010923941,1323010923962) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw35,pw190,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (27262985/33554432:ℚ) (7195709958710,7195709958729) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (27262967/33554432:ℚ) (7195702428767,7195702428786) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (6291447/33554432:ℚ) (704260439602,704260439618) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (6291465/33554432:ℚ) (704263633158,704263633174) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw7,pw190,![pw195,pw196,pw197,pw198]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_leaf box_10111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt50 pt43 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10111011 : RayRectangle := box_1011101.half true true

private def pw199 := cornerPower qLo qHi (14680065/16777216:ℚ) (8092542438505,8092542438520) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (14680063/16777216:ℚ) (8092540691050,8092540691065) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (2097151/16777216:ℚ) (370370090454,370370090465) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (2097153/16777216:ℚ) (370370650283,370370650294) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw7,pw173,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw203.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw203 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_leaf box_10111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt49 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 true check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw204 := cornerPower qLo qHi (16216937/16777216:ℚ) (9475892232666,9475892232673) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (17337495/16777216:ℚ) (10534448221794,10534448221801) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1536873/16777216:ℚ) (226297153938,226297153946) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw204,pw205,pw206,pw206]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt48 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half true false

private def pw207 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (30336729/33554432:ℚ) (8523314928160,8523314928172) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (32577831/33554432:ℚ) (9542639907964,9542639907970) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (976601/33554432:ℚ) (36765944552,36765944556) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (5170905/33554432:ℚ) (516083381006,516083381019) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw35,pw207,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (31457275/33554432:ℚ) (9027664582271,9027664582280) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (31457285/33554432:ℚ) (9027669130825,9027669130834) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (2097157/33554432:ℚ) (123457256646,123457256653) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2097147/33554432:ℚ) (123456323598,123456323605) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw7,pw207,![pw212,pw213,pw214,pw215]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw185.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw185 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111110 : CornerCheck form profiles criticalQ box_10111110 :=
  cornerCheck_leaf box_10111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt54 pt52 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_10111111 : RayRectangle := box_1011111.half true true

private def pw216 := cornerPower qLo qHi (8388605/8388608:ℚ) (9999994331731,9999994331734) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (8388611/8388608:ℚ) (10000005668267,10000005668270) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (3/8388608:ℚ) (604,607) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw216,pw217,pw218,pw218]⟩

private def pw219 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw219.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw219 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111111 : CornerCheck form profiles criticalQ box_10111111 :=
  cornerCheck_leaf box_10111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt53 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_split box_1011111 true check_10111110 check_10111111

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

private def box_11000000 : RayRectangle := box_1100000.half false false

private def pw220 := cornerPower qLo qHi (8948903/16777216:ℚ) (3693042744993,3693042745021) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (7828313/16777216:ℚ) (2987414242977,2987414243005) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (9925465/16777216:ℚ) (4351887202792,4351887202819) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (6851751/16777216:ℚ) (2418683492076,2418683492102) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw35,pw7,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (19994951/33554432:ℚ) (4402036084939,4402036084966) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (17753785/33554432:ℚ) (3646052807437,3646052807465) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (11606343/33554432:ℚ) (1858856745125,1858856745149) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw35,pw35,![pw224,pw225,pw225,pw226]⟩

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_leaf box_11000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt32 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw227 := cornerPower qLo qHi (21115497/33554432:ℚ) (4799401002241,4799401002268) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (16633239/33554432:ℚ) (3288108370743,3288108370770) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (20827543/33554432:ℚ) (4696079942525,4696079942552) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (8532585/33554432:ℚ) (1141488418371,1141488418391) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw227,pw228,pw229,pw230]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt58 pt20 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw231 := cornerPower qLo qHi (9717339/16777216:ℚ) (4208142274139,4208142274167) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (9157029/16777216:ℚ) (3830097683577,3830097683605) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (8108453/16777216:ℚ) (3158621174252,3158621174280) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (6571611/16777216:ℚ) (2263831548260,2263831548285) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw52,pw35,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (21531823/33554432:ℚ) (4950245258809,4950245258835) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (20411217/33554432:ℚ) (4548170359171,4548170359198) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (14119761/33554432:ℚ) (2536161242940,2536161242966) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (11046063/33554432:ℚ) (1718653905990,1718653906013) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw52,pw15,![pw235,pw236,pw237,pw238]⟩

private def gap24Cap : ℚ := pw132.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_uniform pw132 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt36 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw239 := cornerPower qLo qHi (345189/524288:ℚ) (5155950620803,5155950620829) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (310171/524288:ℚ) (4351892067355,4351892067383) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (244635/524288:ℚ) (2987418476915,2987418476942) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (148581/524288:ℚ) (1355389164590,1355389164611) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw239,pw240,pw241,pw242]⟩

private def gap25Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw133.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw133 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt61 pt58 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw243 := cornerPower qLo qHi (11606321/16777216:ℚ) (5576553481584,5576553481609) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (9365199/16777216:ℚ) (3969016650662,3969016650690) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (3217713/16777216:ℚ) (729975588706,729975588722) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw243,pw244,pw244,pw245]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt62 pt59 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw246 := cornerPower qLo qHi (23356589/33554432:ℚ) (5631463200487,5631463200512) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (14392147/33554432:ℚ) (2614142522844,2614142522871) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (26975059/33554432:ℚ) (7075634411787,7075634411806) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (2385069/33554432:ℚ) (151379993553,151379993560) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw3,pw35,![pw246,pw247,pw248,pw249]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt59 pt21 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw250 := cornerPower qLo qHi (12726867/16777216:ℚ) (6453674408049,6453674408071) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (8244653/16777216:ℚ) (3243125540739,3243125540766) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (12438957/16777216:ℚ) (6223811408738,6223811408761) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (143955/16777216:ℚ) (5305005783,5305005787) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw250,pw251,pw252,pw253]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw254 := cornerPower qLo qHi (2953621/4194304:ℚ) (5735906567487,5735906567511) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (2813547/4194304:ℚ) (5310781334545,5310781334570) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (1502827/4194304:ℚ) (1965628833831,1965628833856) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (1118613/4194304:ℚ) (1231014466358,1231014466378) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw52,pw146,![pw254,pw255,pw256,pw257]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt41 pt61 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw258 := cornerPower qLo qHi (24189241/33554432:ℚ) (5952960545976,5952960546000) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (21948103/33554432:ℚ) (5102788445603,5102788445630) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (13559495/33554432:ℚ) (2378521873969,2378521873995) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (7412025/33554432:ℚ) (913189610824,913189610842) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw35,pw146,![pw258,pw259,pw260,pw261]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt66 pt62 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def pw262 := cornerPower qLo qHi (25726113/33554432:ℚ) (6563474652599,6563474652620) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (24605535/33554432:ℚ) (6116154973693,6116154973716) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (9925471/33554432:ℚ) (1450630457471,1450630457493) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (6851745/33554432:ℚ) (806226711700,806226711717) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw262,pw263,pw264,pw265]⟩

private theorem check_110010010 : CornerCheck form profiles criticalQ box_110010010 :=
  cornerCheck_leaf box_110010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt43 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw266 := cornerPower qLo qHi (13143193/16777216:ℚ) (6791470893876,6791470893897) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (12022631/16777216:ℚ) (5896898162456,5896898162480) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (5731175/16777216:ℚ) (1822437629071,1822437629095) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (2657433/16777216:ℚ) (539040947722,539040947736) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw266,pw267,pw268,pw269]⟩

private theorem check_110010011 : CornerCheck form profiles criticalQ box_110010011 :=
  cornerCheck_leaf box_110010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt68 pt67 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw270 := cornerPower qLo qHi (6851733/8388608:ℚ) (7256020263510,7256020263529) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (5731179/8388608:ℚ) (5467318935183,5467318935208) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (3634027/8388608:ℚ) (2655708165393,2655708165420) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (560277/8388608:ℚ) (137155747014,137155747021) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw270,pw271,pw272,pw273]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt69 pt63 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw274 := cornerPower qLo qHi (3706003/4194304:ℚ) (8218673105711,8218673105725) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (2585453/4194304:ℚ) (4644751852755,4644751852782) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (488301/4194304:ℚ) (330894037996,330894038007) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw274,pw275,pw275,pw276]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt70 pt65 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw277 := cornerPower qLo qHi (14967959/16777216:ℚ) (8345522269073,8345522269086) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (6003561/16777216:ℚ) (1961615351810,1961615351834) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (18586473/16777216:ℚ) (11762361386992,11762361387008) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw277,pw278,pw279,pw278]⟩

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_leaf box_11010 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt65 pt23 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw280 := cornerPower qLo qHi (1066569/1048576:ℚ) (10273332790696,10273332790701) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (506295/1048576:ℚ) (3153848021136,3153848021163) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1030583/1048576:ℚ) (9729397196495,9729397196500) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw280,pw281,pw282,pw281]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def pw283 := cornerPower qLo qHi (28383531/33554432:ℚ) (7670071746216,7670071746232) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (26142421/33554432:ℚ) (6732611998002,6732611998023) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (9365205/33554432:ℚ) (1323006893649,1323006893670) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (3217707/33554432:ℚ) (243324477100,243324477109) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw35,pw190,![pw283,pw284,pw285,pw286]⟩

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_leaf box_11100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt51 pt69 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def pw287 := cornerPower qLo qHi (7620169/8388608:ℚ) (8587504326022,8587504326034) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (7059895/8388608:ℚ) (7608508496658,7608508496675) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (1817015/8388608:ℚ) (885237213404,885237213421) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (280137/8388608:ℚ) (45718194339,45718194344) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw35,pw173,![pw287,pw288,pw289,pw290]⟩

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_leaf box_11100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt52 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw291 := cornerPower qLo qHi (15800611/16777216:ℚ) (9093227220497,9093227220506) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (13559517/16777216:ℚ) (7135583971519,7135583971539) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (5170909/16777216:ℚ) (1548252041272,1548252041294) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (976605/16777216:ℚ) (110298549685,110298549691) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw15,pw173,![pw291,pw292,pw293,pw294]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt75 pt70 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def pw295 := cornerPower qLo qHi (32577821/33554432:ℚ) (9542635265321,9542635265327) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (30336739/33554432:ℚ) (8523319381223,8523319381235) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (5170915/33554432:ℚ) (516084962882,516084962895) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (976611/33554432:ℚ) (36766541242,36766541246) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw35,pw207,![pw295,pw296,pw297,pw298]⟩

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_leaf box_11100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt55 pt75 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11100101 : RayRectangle := box_1110010.half true true

private def pw299 := cornerPower qLo qHi (17337483/16777216:ℚ) (10534436665314,10534436665320) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (16216949/16777216:ℚ) (9475903346186,9475903346192) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1536885/16777216:ℚ) (226299954481,226299954490) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw299,pw300,pw301,pw301]⟩

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_leaf box_11100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt56 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw302 := cornerPower qLo qHi (4474439/4194304:ℚ) (11079079178718,11079079178728) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (3914169/4194304:ℚ) (8962288092581,8962288092591) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (768441/4194304:ℚ) (678897763036,678897763051) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw302,pw303,pw304,pw304]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt78 pt76 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw305 := cornerPower qLo qHi (16921157/16777216:ℚ) (10136323510141,10136323510145) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (12438971/16777216:ℚ) (6223822511209,6223822511232) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (8244667/16777216:ℚ) (3243134269219,3243134269246) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (4050363/16777216:ℚ) (1051283907856,1051283907875) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw3,pw173,![pw305,pw306,pw307,pw308]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_leaf box_111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt76 pt71 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw309 := cornerPower qLo qHi (9509151/8388608:ℚ) (12198435385446,12198435385466) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (7268065/8388608:ℚ) (7967143607710,7967143607725) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (3073761/8388608:ℚ) (2036690138496,2036690138521) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw309,pw310,pw311,pw311]⟩

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_leaf box_111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt79 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw312 := cornerPower qLo qHi (19162249/16777216:ℚ) (12345095951222,12345095951242) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (10197879/16777216:ℚ) (4542711875855,4542711875882) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (14392183/16777216:ℚ) (7842458660401,7842458660417) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw173,![pw312,pw313,pw314,pw313]⟩

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_leaf box_11110 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt80 pt73 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def pw315 := cornerPower qLo qHi (10629697/8388608:ℚ) (14554029634654,14554029634694) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (6147519/8388608:ℚ) (6110065689575,6110065689598) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw315,pw316,pw316,pw316]⟩

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_leaf box_11111 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(28580247/100000000:ℚ), (71419753/200000000:ℚ), (71419753/200000000:ℚ)], ![(28580247/100000000:ℚ), (178549409/500000000:ℚ), (44637339/125000000:ℚ)], ![(264762939/1000000000:ℚ), (91497353/250000000:ℚ), (369247649/1000000000:ℚ)], ![(264960631/1000000000:ℚ), (182807741/500000000:ℚ), (369423887/1000000000:ℚ)], ![(244764653/1000000000:ℚ), (188608761/500000000:ℚ), (15120713/40000000:ℚ)], ![(48727773/200000000:ℚ), (188073549/500000000:ℚ), (380214037/1000000000:ℚ)], ![(99315483/500000000:ℚ), (400684517/1000000000:ℚ), (400684517/1000000000:ℚ)], ![(99315483/500000000:ℚ), (200342257/500000000:ℚ), (10017113/25000000:ℚ)]]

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

end HlawkaCompactBox1001Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(159888783/500000000:ℚ), (170066439/500000000:ℚ), (85022389/250000000:ℚ)], ![(63955579/200000000:ℚ), (34001577/100000000:ℚ), (68041267/200000000:ℚ)], ![(279709439/1000000000:ℚ), (71859861/200000000:ℚ), (45123907/125000000:ℚ)], ![(27958681/100000000:ℚ), (178765681/500000000:ℚ), (90720457/250000000:ℚ)], ![(53029093/200000000:ℚ), (181787819/500000000:ℚ), (371278897/1000000000:ℚ)], ![(281639877/1000000000:ℚ), (362405633/1000000000:ℚ), (35595449/100000000:ℚ)], ![(140509787/500000000:ℚ), (356335207/1000000000:ℚ), (362645219/1000000000:ℚ)], ![(132833701/500000000:ℚ), (356991957/1000000000:ℚ), (377340641/1000000000:ℚ)], ![(249761347/1000000000:ℚ), (187460069/500000000:ℚ), (75063703/200000000:ℚ)], ![(249761347/1000000000:ℚ), (46224297/125000000:ℚ), (380444277/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(28580247/100000000:ℚ), (71419753/200000000:ℚ), (71419753/200000000:ℚ)], ![(28580247/100000000:ℚ), (178549409/500000000:ℚ), (44637339/125000000:ℚ)], ![(264762939/1000000000:ℚ), (91497353/250000000:ℚ), (369247649/1000000000:ℚ)], ![(264960631/1000000000:ℚ), (182807741/500000000:ℚ), (369423887/1000000000:ℚ)], ![(244764653/1000000000:ℚ), (188608761/500000000:ℚ), (15120713/40000000:ℚ)], ![(48727773/200000000:ℚ), (188073549/500000000:ℚ), (380214037/1000000000:ℚ)], ![(99315483/500000000:ℚ), (400684517/1000000000:ℚ), (400684517/1000000000:ℚ)], ![(99315483/500000000:ℚ), (200342257/500000000:ℚ), (10017113/25000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · refine ⟨cornerShift 2 HlawkaCompactBox1000Chart2.center x y,?_⟩
    intro j
    have H := HlawkaCompactBox1000Chart2.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 2 HlawkaCompactBox1001Chart2.center x y,?_⟩
    intro j
    have H := HlawkaCompactBox1001Chart2.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

