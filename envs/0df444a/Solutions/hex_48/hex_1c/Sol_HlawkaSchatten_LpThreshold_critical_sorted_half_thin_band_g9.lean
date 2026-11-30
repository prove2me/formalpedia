-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:04:41.828444+00:00
-- url     : https://prove2.me/submissions/75157b89-7669-424e-b746-e65427c37b3c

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

namespace HlawkaHalfThinBandBox011Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(467509/500000:ℚ), (414027/500000:ℚ), (-11923/15625:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)] ![(10592509/50000000:ℚ), (16289027/50000000:ℚ), (180613/390625:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)] ![(10592509/50000000:ℚ), (15289027/50000000:ℚ), (376851/781250:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (17/50:ℚ), (7/50:ℚ), (3/100:ℚ)] ![(8467509/50000000:ℚ), (18414027/50000000:ℚ), (180613/390625:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (9/25:ℚ), (7/50:ℚ), (1/100:ℚ)] ![(7467509/50000000:ℚ), (18414027/50000000:ℚ), (376851/781250:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)] ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)] ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (33/100:ℚ), (7/50:ℚ), (3/100:ℚ)] ![(17/100:ℚ), (9/25:ℚ), (47/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (7/20:ℚ), (7/50:ℚ), (1/100:ℚ)] ![(3/20:ℚ), (9/25:ℚ), (49/100:ℚ)]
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

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (467509/500000:ℚ) (8989814887730,8989814887739) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (532491/500000:ℚ) (11049343338629,11049343338639) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1977/4000:ℚ) (3272781121837,3272781121864) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4023/4000:ℚ) (10091288490544,10091288490548) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (3977/4000:ℚ) (9909018046810,9909018046814) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1784063/2000000:ℚ) (8343618973512,8343618973525) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1215937/2000000:ℚ) (4544222767914,4544222767941) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2784063/2000000:ℚ) (16891895188543,16891895188606) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (902527/2000000:ℚ) (2833249608615,2833249608642) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (1097473/2000000:ℚ) (3862793341732,3862793341759) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1902527/2000000:ℚ) (9238631276190,9238631276198) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_sharp box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half false true

private def box_00010 : RayRectangle := box_0001.half false false

private def pw19 := cornerPower qLo qHi (3482153/4000000:ℚ) (8027235658726,8027235658741) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (1517847/4000000:ℚ) (2152767207080,2152767207105) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (6482153/4000000:ℚ) (21493250811917,21493250812031) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw19,pw20,pw19,pw21]⟩

private def pw22 := cornerPower qLo qHi (1719081/4000000:ℚ) (2622366368907,2622366368933) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (1280919/4000000:ℚ) (1645035603316,1645035603339) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (3719081/4000000:ℚ) (8909977033927,8909977033937) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (4719081/4000000:ℚ) (12995597466599,12995597466625) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_sharp box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_00011 : RayRectangle := box_0001.half false true

private def pw32 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (169809/200000:ℚ) (7715389194285,7715389194302) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (30191/200000:ℚ) (499463877117,499463877130) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (369809/200000:ℚ) (26491207019091,26491207019267) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw32,pw0,![pw33,pw34,pw33,pw35]⟩

private def pw36 := cornerPower qLo qHi (408277/1000000:ℚ) (2417564830144,2417564830170) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (91723/1000000:ℚ) (226760253532,226760253541) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (908277/1000000:ℚ) (8585737356005,8585737356017) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (1408277/1000000:ℚ) (17205410598818,17205410598884) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw32,pw3,![pw36,pw37,pw38,pw39]⟩

private def gap2Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (64/119:ℚ) (7730411260646,7730411260700) (by decide +kernel)

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_sharp box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw41,pw15,pw42] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw43 := cornerPower qLo qHi (136933/500000:ℚ) (1283863966767,1283863966787) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (488067/500000:ℚ) (9624382082094,9624382082099) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (511933/500000:ℚ) (10380898945031,10380898945037) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw43,pw44,pw45,pw43]⟩

private def pw46 := cornerPower qLo qHi (461759/2000000:ℚ) (979466731029,979466731047) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (1038241/2000000:ℚ) (3537616425121,3537616425149) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (1961759/2000000:ℚ) (9698646547294,9698646547299) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (1461759/2000000:ℚ) (6084160584436,6084160584460) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_sharp box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw50,pw51,pw30] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw52 := cornerPower qLo qHi (81837/500000:ℚ) (567789417241,567789417255) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (480663/500000:ℚ) (9394002759752,9394002759759) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (519337/500000:ℚ) (10619865341562,10619865341570) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw52,pw53,pw54,pw52]⟩

private def pw55 := cornerPower qLo qHi (1931/16000:ℚ) (350323417149,350323417160) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (8069/16000:ℚ) (3379015819803,3379015819830) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (15931/16000:ℚ) (9931734757162,9931734757166) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (9931/16000:ℚ) (4695820321149,4695820321176) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw60.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private theorem check_001010 : CornerCheck form profiles criticalQ box_001010 :=
  cornerCheck_sharp box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw62,pw63,pw64] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw65 := cornerPower qLo qHi (26741/500000:ℚ) (96439910832,96439910838) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (473259/500000:ℚ) (9165690026726,9165690026734) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (526741/500000:ℚ) (10860833003270,10860833003280) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw32,![pw65,pw66,pw67,pw65]⟩

private def pw68 := cornerPower qLo qHi (20991/2000000:ℚ) (7300694517,7300694520) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (979009/2000000:ℚ) (3223116365828,3223116365856) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (2020991/2000000:ℚ) (10166859650475,10166859650479) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (1020991/2000000:ℚ) (3444912063384,3444912063412) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw32,![pw68,pw69,pw70,pw71]⟩

private def gap4Cap : ℚ := 4*(pw59.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw59 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private theorem check_001011 : CornerCheck form profiles criticalQ box_001011 :=
  cornerCheck_sharp box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw73,pw74,pw75] (by decide +kernel) (gx:=gap0Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw76 := cornerPower qLo qHi (167509/800000:ℚ) (838934966362,838934966379) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (232491/800000:ℚ) (1410510217611,1410510217633) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (767509/800000:ℚ) (9363977394818,9363977394825) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw76,pw77,pw78,pw78]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_sharp box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt9 pt5 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw80,pw62,pw81] (by decide +kernel) (gx:=gap1Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw82 := cornerPower qLo qHi (187893/1000000:ℚ) (706603086057,706603086072) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (62107/1000000:ℚ) (122228654432,122228654439) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (937893/1000000:ℚ) (9033665720757,9033665720766) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (1187893/1000000:ℚ) (13137697354946,13137697354973) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw32,pw13,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (64/91:ℚ) (8640856229289,8640856229325) (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_sharp box_001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt14 pt7 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw87,pw73,pw88] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw89 := cornerPower qLo qHi (396777/4000000:ℚ) (256725335761,256725335770) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1103223/4000000:ℚ) (1298306504777,1298306504798) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (3896777/4000000:ℚ) (9594086757642,9594086757647) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (3396777/4000000:ℚ) (7717538918699,7717538918716) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_sharp box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw94,pw17,pw73] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw95 := cornerPower qLo qHi (43991/4000000:ℚ) (7862126748,7862126751) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1043991/4000000:ℚ) (1189573129688,1189573129708) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (3956009/4000000:ℚ) (9826251335452,9826251335456) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (2956009/4000000:ℚ) (6191679335842,6191679335865) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw13,pw32,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_sharp box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw99,pw50,pw100] (by decide +kernel) (gx:=gap1Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw101 := cornerPower qLo qHi (77701/1000000:ℚ) (174328254656,174328254664) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (47299/1000000:ℚ) (79376153036,79376153042) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (952701/1000000:ℚ) (9260768620204,9260768620212) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (1077701/1000000:ℚ) (11259226721459,11259226721471) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw32,pw26,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw106 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def pw107 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_sharp box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt15 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw106,pw62,pw107] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw108 := cornerPower qLo qHi (176393/4000000:ℚ) (71032758624,71032758629) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (1073607/4000000:ℚ) (1243501143609,1243501143629) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (3926393/4000000:ℚ) (9709912952881,9709912952886) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3176393/4000000:ℚ) (6939120406559,6939120406579) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw13,pw59,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (707581/8000000:ℚ) (214060771824,214060771832) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1292419/8000000:ℚ) (556168442151,556168442165) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (7707581/8000000:ℚ) (9426883968312,9426883968318) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw112,pw113,pw114,pw114]⟩

private def pw115 := cornerPower qLo qHi (266813/8000000:ℚ) (45624259155,45624259160) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (1233187/8000000:ℚ) (516313747447,516313747461) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (7766813/8000000:ℚ) (9541963870408,9541963870414) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (7266813/8000000:ℚ) (8586855436456,8586855436467) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw26,pw59,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw120 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw120.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw121 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private theorem check_001111100 : CornerCheck form profiles criticalQ box_001111100 :=
  cornerCheck_sharp box_001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw61,pw62,pw73] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw122 := cornerPower qLo qHi (34791/1600000:ℚ) (23160995974,23160995978) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (234791/1600000:ℚ) (477563550121,477563550134) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1565209/1600000:ℚ) (9657558305368,9657558305373) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (1365209/1600000:ℚ) (7776121775169,7776121775185) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw26,pw32,![pw122,pw123,pw124,pw125]⟩

private def gap6Cap : ℚ := 4*(pw119.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw119 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw126 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def pw127 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private theorem check_001111101 : CornerCheck form profiles criticalQ box_001111101 :=
  cornerCheck_sharp box_001111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt17 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw61,pw17,pw127] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw128 := cornerPower qLo qHi (4521/200000:ℚ) (24630649641,24630649645) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (7979/200000:ℚ) (60604969716,60604969721) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (192021/200000:ℚ) (9375098779383,9375098779390) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (204521/200000:ℚ) (10360642211144,10360642211149) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw32,pw59,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_sharp box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt18 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw72,pw62,pw16] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw133 := cornerPower qLo qHi (447653/16000000:ℚ) (34535865712,34535865716) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1552347/16000000:ℚ) (247870634111,247870634120) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (15447653/16000000:ℚ) (9458395514097,9458395514103) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw59,pw59,![pw133,pw134,pw135,pw135]⟩

private def pw136 := cornerPower qLo qHi (433883/16000000:ℚ) (32867313312,32867313316) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1433883/16000000:ℚ) (218566376075,218566376083) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (15566117/16000000:ℚ) (9573616698811,9573616698817) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (14566117/16000000:ℚ) (8617301141091,8617301141103) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw59,pw32,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_sharp box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw140,pw62,pw73] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def pw141 := cornerPower qLo qHi (32491/1000000:ℚ) (43772392688,43772392692) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (967509/1000000:ℚ) (9489945853986,9489945853992) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw32,pw32,![pw141,pw141,pw142,pw142]⟩

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_sharp box_0011111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt23 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw121,pw62,pw51] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 false check_0011111110 check_0011111111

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

private def pw143 := cornerPower qLo qHi (1612117/2000000:ℚ) (7105497844076,7105497844095) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (612117/2000000:ℚ) (1531155603175,1531155603197) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (4612117/2000000:ℚ) (37595498714892,37595498715230) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw143,pw144,pw143,pw145]⟩

private def pw146 := cornerPower qLo qHi (730581/2000000:ℚ) (2026740889831,2026740889856) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (1730581/2000000:ℚ) (7950675424935,7950675424950) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (3730581/2000000:ℚ) (26861051863614,26861051863796) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw146,pw146,pw147,pw148]⟩

private def gap7Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw149 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw150 := cornerPower (2-qHi) (2-qLo) (16/37:ℚ) (7061426198534,7061426198600) (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_sharp box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw149,pw127,pw150] (by decide +kernel) (gx:=gap7Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw151 := cornerPower qLo qHi (11923/15625:ℚ) (6514344918216,6514344918238) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (43173/15625:ℚ) (50071440770896,50071440771442) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw151,pw151,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (5036/15625:ℚ) (1661956172944,1661956172968) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (25697/31250:ℚ) (7333808149139,7333808149158) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (36286/15625:ℚ) (38016138798055,38016138798399) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw153,pw154,pw154,pw155]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw156 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw157 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw158 := cornerPower (2-qHi) (2-qLo) (64/177:ℚ) (6556004103482,6556004103556) (by decide +kernel)

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_sharp box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw156,pw157,pw40,pw158] (by decide +kernel) (gx:=gap8Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw159 := cornerPower qLo qHi (289813/2000000:ℚ) (468118416788,468118416800) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (789813/2000000:ℚ) (2293287840371,2293287840397) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1789813/2000000:ℚ) (8386280867330,8386280867343) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (3289813/2000000:ℚ) (22007754025685,22007754025805) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw165 := cornerPower (2-qHi) (2-qLo) (8/15:ℚ) (7703609050871,7703609050926) (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_sharp box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt28 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw163,pw164,pw30,pw165] (by decide +kernel) (gx:=gap7Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw166 := cornerPower qLo qHi (665599/4000000:ℚ) (582849176663,582849176677) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3665599/4000000:ℚ) (8707752700571,8707752700582) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (5665599/4000000:ℚ) (17362964980186,17362964980253) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw166,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (224831/4000000:ℚ) (104345532573,104345532579) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (724831/4000000:ℚ) (667172281893,667172281908) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (3724831/4000000:ℚ) (8931820627386,8931820627395) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (5224831/4000000:ℚ) (15271267187879,15271267187926) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw169,pw170,pw171,pw172]⟩

private def gap9Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw173 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def pw174 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_sharp box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw174,pw30,pw88] (by decide +kernel) (gx:=gap9Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def pw175 := cornerPower qLo qHi (107127/1600000:ℚ) (137690407308,137690407315) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (1507127/1600000:ℚ) (9095745787837,9095745787846) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1907127/1600000:ℚ) (13208960974844,13208960974871) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw175,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (345901/8000000:ℚ) (68848131088,68848131093) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (654099/8000000:ℚ) (188989672779,188989672787) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (7654099/8000000:ℚ) (9323418946868,9323418946875) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (8654099/8000000:ℚ) (11326552369397,11326552369410) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw26,pw32,![pw178,pw179,pw180,pw181]⟩

private def gap10Cap : ℚ := 4*(pw59.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw59 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw182 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_sharp box_01101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt26 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw132,pw73,pw107] (by decide +kernel) (gx:=gap10Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw183 := cornerPower qLo qHi (215937/4000000:ℚ) (97879298561,97879298567) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (784063/4000000:ℚ) (755627445650,755627445666) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (3784063/4000000:ℚ) (9157982628244,9157982628253) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (4784063/4000000:ℚ) (13280366776159,13280366776188) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw32,![pw183,pw184,pw185,pw186]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw60.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw187 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_sharp box_01101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt33 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw173,pw73,pw187] (by decide +kernel) (gx:=gap11Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw188 := cornerPower qLo qHi (30191/400000:ℚ) (166487959038,166487959045) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (169809/400000:ℚ) (2571796398093,2571796398120) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (369809/400000:ℚ) (8830402339751,8830402339761) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (569809/400000:ℚ) (17521048788567,17521048788637) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw32,![pw188,pw189,pw190,pw191]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_sharp box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt36 pt31 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw86,pw30,pw192] (by decide +kernel) (gx:=gap12Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw193 := cornerPower qLo qHi (1851/15625:ℚ) (340148979485,340148979495) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (13774/15625:ℚ) (8188560024599,8188560024613) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (29399/15625:ℚ) (27232785764231,27232785764417) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw0,pw32,![pw193,pw194,pw194,pw195]⟩

private def gap13Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw196 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw197 := cornerPower (2-qHi) (2-qLo) (64/149:ℚ) (7041717942690,7041717942756) (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_sharp box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt37 pt30 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw196,pw15,pw197] (by decide +kernel) (gx:=gap8Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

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

private def pw198 := cornerPower qLo qHi (83451/500000:ℚ) (585639956160,585639956174) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (458451/500000:ℚ) (8715318061775,8715318061786) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (541549/500000:ℚ) (11348725457025,11348725457037) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw198,pw199,pw200,pw198]⟩

private def pw201 := cornerPower qLo qHi (419777/2000000:ℚ) (842126677310,842126677327) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (919777/2000000:ℚ) (2919556885461,2919556885488) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (2080223/2000000:ℚ) (10643169977452,10643169977459) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (580223/2000000:ℚ) (1406648510065,1406648510087) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_sharp box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt39 pt13 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw30,pw205,pw99] (by decide +kernel) (gx:=gap0Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw206 := cornerPower qLo qHi (193643/500000:ℚ) (2223544616887,2223544616913) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (443643/500000:ℚ) (8273376714652,8273376714666) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (556357/500000:ℚ) (11844485239517,11844485239534) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw206,pw207,pw208,pw206]⟩

private def pw209 := cornerPower qLo qHi (172109/400000:ℚ) (2627225340390,2627225340417) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (427891/400000:ℚ) (11127481009448,11127481009459) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (27891/400000:ℚ) (146838135401,146838135408) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw209,pw209,pw210,pw211]⟩

private def pw212 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_sharp box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw127,pw212,pw41] (by decide +kernel) (gx:=gap0Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw213 := cornerPower qLo qHi (199393/2000000:ℚ) (258788640614,258788640624) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (949393/2000000:ℚ) (3069951688690,3069951688717) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (2050607/2000000:ℚ) (10404008785895,10404008785900) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (800607/2000000:ℚ) (2343160777452,2343160777478) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (484759/4000000:ℚ) (352636940061,352636940072) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (984759/4000000:ℚ) (1084390552240,1084390552259) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (4015241/4000000:ℚ) (10060458299632,10060458299636) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (2515241/4000000:ℚ) (4793592817539,4793592817565) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_sharp box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt43 pt17 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw14,pw51,pw221] (by decide +kernel) (gx:=gap1Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw222 := cornerPower qLo qHi (925527/4000000:ℚ) (982845973889,982845973907) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (4074473/4000000:ℚ) (10296695090546,10296695090551) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (2074473/4000000:ℚ) (3532193188290,3532193188318) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw222,pw222,pw223,pw224]⟩

private def pw225 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private def pw226 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_sharp box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt40 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw225,pw63,pw226] (by decide +kernel) (gx:=gap1Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def box_1001010000 : RayRectangle := box_100101000.half true false

private def pw227 := cornerPower qLo qHi (154183/4000000:ℚ) (57388619511,57388619516) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (1029183/4000000:ℚ) (1162941314124,1162941314144) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (3970817/4000000:ℚ) (9884612097908,9884612097912) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (2845817/4000000:ℚ) (5829865087421,5829865087445) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw13,pw119,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (394339/8000000:ℚ) (84743210593,84743210598) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (1144339/8000000:ℚ) (458609702394,458609702407) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (7855661/8000000:ℚ) (9715547965779,9715547965784) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (6605661/8000000:ℚ) (7381978852209,7381978852227) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw26,pw119,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap14Cap : ℚ := 4*(pw235.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw235 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw236 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_1001010000 : CornerCheck form profiles criticalQ box_1001010000 :=
  cornerCheck_sharp box_1001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt46 pt22 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw236,pw17,pw100] (by decide +kernel) (gx:=gap3Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1001010001 : RayRectangle := box_100101000.half true true

private def pw237 := cornerPower qLo qHi (423/6400:ℚ) (134895811987,134895811994) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (1623/6400:ℚ) (1136532710191,1136532710211) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (6377/6400:ℚ) (9943100310414,9943100310417) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (4377/6400:ℚ) (5476155289876,5476155289901) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw59,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (614723/8000000:ℚ) (171277812832,171277812839) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (1114723/8000000:ℚ) (439940659858,439940659870) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (7885277/8000000:ℚ) (9773665653305,9773665653309) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (6385277/8000000:ℚ) (6995454456722,6995454456742) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw26,pw59,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw245.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010001 : CornerCheck form profiles criticalQ box_1001010001 :=
  cornerCheck_sharp box_1001010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw236,pw17,pw157] (by decide +kernel) (gx:=gap3Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_100101000 : CornerCheck form profiles criticalQ box_100101000 :=
  cornerCheck_split box_100101000 true check_1001010000 check_1001010001

private def box_100101001 : RayRectangle := box_10010100.half true true

private def pw246 := cornerPower qLo qHi (1055491/8000000:ℚ) (403469577471,403469577482) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (7944509/8000000:ℚ) (9890284311588,9890284311592) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (5944509/8000000:ℚ) (6245698987113,6245698987135) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw246,pw246,pw247,pw248]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw120.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw249 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private theorem check_100101001 : CornerCheck form profiles criticalQ box_100101001 :=
  cornerCheck_sharp box_100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt44 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw249,pw236,pw50,pw156] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def pw250 := cornerPower qLo qHi (874651/16000000:ℚ) (99844768768,99844768774) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (1374651/16000000:ℚ) (204430097589,204430097598) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (15625349/16000000:ℚ) (9631420175085,9631420175091) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (14125349/16000000:ℚ) (8207682878779,8207682878793) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw59,pw119,![pw250,pw251,pw252,pw253]⟩

private theorem check_10010101000 : CornerCheck form profiles criticalQ box_10010101000 :=
  cornerCheck_sharp box_10010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt47 pt25 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw140,pw62,pw127] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw254 := cornerPower qLo qHi (1315419/16000000:ℚ) (190645751482,190645751490) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (15684581/16000000:ℚ) (9689351970368,9689351970373) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (13684581/16000000:ℚ) (7805474476882,7805474476898) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw59,pw59,![pw254,pw254,pw255,pw256]⟩

private theorem check_10010101001 : CornerCheck form profiles criticalQ box_10010101001 :=
  cornerCheck_sharp box_10010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt49 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw140,pw17,pw196] (by decide +kernel) (gx:=gap5Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def pw257 := cornerPower qLo qHi (953739/32000000:ℚ) (38175991200,38175991205) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (1953739/32000000:ℚ) (118961462383,118961462390) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (31046261/32000000:ℚ) (9531747392352,9531747392358) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (30046261/32000000:ℚ) (9049741010401,9049741010410) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw119,pw32,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (73411/1280000:ℚ) (107733348496,107733348502) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1246589/1280000:ℚ) (9589457616841,9589457616847) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (1166589/1280000:ℚ) (8632538902639,8632538902650) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw119,pw119,![pw261,pw261,pw262,pw263]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw245.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_sharp box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt51 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw132,pw62,pw30] (by decide +kernel) (gx:=gap17Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def pw264 := cornerPower qLo qHi (60039/1000000:ℚ) (115841140923,115841140930) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (28789/1000000:ℚ) (36135320142,36135320146) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (971211/1000000:ℚ) (9547562719656,9547562719662) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (939961/1000000:ℚ) (9065256486293,9065256486302) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw32,pw119,![pw264,pw265,pw266,pw267]⟩

private def gap18Cap : ℚ := 4*(pw235.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw235 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_sharp box_100101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt26 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw120,pw62,pw73] (by decide +kernel) (gx:=gap18Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw268 := cornerPower qLo qHi (2716811/32000000:ℚ) (200614186580,200614186589) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (1716811/32000000:ℚ) (96921486592,96921486598) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (31283189/32000000:ℚ) (9647296307139,9647296307144) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (28283189/32000000:ℚ) (8222649352798,8222649352812) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw119,pw59,![pw268,pw269,pw270,pw271]⟩

private theorem check_100101010110 : CornerCheck form profiles criticalQ box_100101010110 :=
  cornerCheck_sharp box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt54 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw132,pw62,pw127] (by decide +kernel) (gx:=gap17Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def pw272 := cornerPower qLo qHi (87587/1000000:ℚ) (210768888395,210768888403) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (25087/1000000:ℚ) (29052683723,29052683727) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (974913/1000000:ℚ) (9605308198509,9605308198515) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (912413/1000000:ℚ) (8647786597542,8647786597553) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw32,pw59,![pw272,pw273,pw274,pw275]⟩

private theorem check_100101010111 : CornerCheck form profiles criticalQ box_100101010111 :=
  cornerCheck_sharp box_100101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw120,pw62,pw30] (by decide +kernel) (gx:=gap18Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw276 := cornerPower qLo qHi (439391/3200000:ℚ) (429822062601,429822062613) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (239391/3200000:ℚ) (164159266567,164159266574) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (3160609/3200000:ℚ) (9805599713646,9805599713650) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (2560609/3200000:ℚ) (7023684477973,7023684477993) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw59,pw26,![pw276,pw277,pw278,pw279]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_sharp box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt52 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw249,pw249,pw17,pw100] (by decide +kernel) (gx:=gap5Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def box_100101011100 : RayRectangle := box_10010101110.half true false

private def box_1001010111000 : RayRectangle := box_100101011100.half false false

private def pw280 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (1756187/16000000:ℚ) (301405006104,301405006114) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1256187/16000000:ℚ) (177219833302,177219833310) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (15743813/16000000:ℚ) (9747411883313,9747411883317) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (13243813/16000000:ℚ) (7410774096124,7410774096142) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw59,pw280,![pw281,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (5347649/64000000:ℚ) (195606531911,195606531919) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (4347649/64000000:ℚ) (140890555081,140890555088) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (62652351/64000000:ℚ) (9668315699242,9668315699247) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (55652351/64000000:ℚ) (8013059904590,8013059904605) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw285,pw59,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower qLo qHi (7110721/64000000:ℚ) (307272463975,307272463985) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (4110721/64000000:ℚ) (128916789901,128916789908) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (62889279/64000000:ℚ) (9726329145913,9726329145918) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (53889279/64000000:ℚ) (7614454623249,7614454623266) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw285,pw280,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-3/64:ℚ) pw126.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw120.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111000 : CornerCheck form profiles criticalQ box_1001010111000 :=
  cornerCheck_sharp box_1001010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw132,pw62,pw40] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1001010111001 : RayRectangle := box_100101011100.half false true

private def pw295 := cornerPower qLo qHi (3598347/32000000:ℚ) (313181567593,313181567603) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (1598347/32000000:ℚ) (86537577828,86537577833) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (31401653/32000000:ℚ) (9705263261115,9705263261120) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (27401653/32000000:ℚ) (7820166128468,7820166128484) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw119,pw280,![pw295,pw296,pw297,pw298]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-3/64:ℚ) (-1/32:ℚ) pw245.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-3/64:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw245 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111001 : CornerCheck form profiles criticalQ box_1001010111001 :=
  cornerCheck_sharp box_1001010111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt56 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw182,pw62,pw196] (by decide +kernel) (gx:=gap21Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_100101011100 : CornerCheck form profiles criticalQ box_100101011100 :=
  cornerCheck_split box_100101011100 false check_1001010111000 check_1001010111001

private def box_100101011101 : RayRectangle := box_10010101110.half true true

private def pw299 := cornerPower qLo qHi (4479883/32000000:ℚ) (443227786616,443227786628) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (1479883/32000000:ℚ) (76594527664,76594527670) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (31520117/32000000:ℚ) (9763358277717,9763358277722) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (26520117/32000000:ℚ) (7425187228223,7425187228240) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw119,pw26,![pw299,pw300,pw301,pw302]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw132.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101011101 : CornerCheck form profiles criticalQ box_100101011101 :=
  cornerCheck_sharp box_100101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt58 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw249,pw132,pw17,pw100] (by decide +kernel) (gx:=gap17Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_10010101110 : CornerCheck form profiles criticalQ box_10010101110 :=
  cornerCheck_split box_10010101110 true check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half false false

private def box_1001010111100 : RayRectangle := box_100101011110.half true false

private def pw303 := cornerPower qLo qHi (1103919/12800000:ℚ) (205668406216,205668406225) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (503919/12800000:ℚ) (59342609733,59342609738) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (12496081/12800000:ℚ) (9626293803681,9626293803686) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (11496081/12800000:ℚ) (8434229316879,8434229316892) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw235,pw59,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower qLo qHi (7282667/64000000:ℚ) (319132109740,319132109751) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (2282667/64000000:ℚ) (50744676537,50744676541) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (62717333/64000000:ℚ) (9684214238489,9684214238494) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (55717333/64000000:ℚ) (8027894482963,8027894482977) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw235,pw280,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw311.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw311 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111100 : CornerCheck form profiles criticalQ box_1001010111100 :=
  cornerCheck_sharp box_1001010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt62 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw120,pw62,pw28] (by decide +kernel) (gx:=gap23Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1001010111101 : RayRectangle := box_100101011110.half true true

private def pw312 := cornerPower qLo qHi (9045739/64000000:ℚ) (449987478686,449987478698) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (2045739/64000000:ℚ) (42653868044,42653868049) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (62954261/64000000:ℚ) (9742262808754,9742262808759) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (53954261/64000000:ℚ) (7629012619809,7629012619826) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw235,pw26,![pw312,pw313,pw314,pw315]⟩

private theorem check_1001010111101 : CornerCheck form profiles criticalQ box_1001010111101 :=
  cornerCheck_sharp box_1001010111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw120,pw17,pw40] (by decide +kernel) (gx:=gap23Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_100101011110 : CornerCheck form profiles criticalQ box_100101011110 :=
  cornerCheck_split box_100101011110 true check_1001010111100 check_1001010111101

private def box_100101011111 : RayRectangle := box_10010101111.half false true

private def box_1001010111110 : RayRectangle := box_100101011111.half true false

private def pw316 := cornerPower qLo qHi (23027/200000:ℚ) (325123886673,325123886684) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (4277/200000:ℚ) (22557231062,22557231066) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (195723/200000:ℚ) (9663182087625,9663182087631) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (176973/200000:ℚ) (8237625887518,8237625887531) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw32,pw280,![pw316,pw317,pw318,pw319]⟩

private def gap24Cap : ℚ := 4*(pw294.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw294 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111110 : CornerCheck form profiles criticalQ box_1001010111110 :=
  cornerCheck_sharp box_1001010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt57 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw126,pw62,pw127] (by decide +kernel) (gx:=gap24Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1001010111111 : RayRectangle := box_100101011111.half true true

private def pw320 := cornerPower qLo qHi (142683/1000000:ℚ) (456784857222,456784857235) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (17683/1000000:ℚ) (16689444868,16689444872) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (982317/1000000:ℚ) (9721184185170,9721184185175) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (857317/1000000:ℚ) (7834867973844,7834867973860) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw32,pw26,![pw320,pw321,pw322,pw323]⟩

private theorem check_1001010111111 : CornerCheck form profiles criticalQ box_1001010111111 :=
  cornerCheck_sharp box_1001010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw126,pw62,pw196] (by decide +kernel) (gx:=gap24Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_100101011111 : CornerCheck form profiles criticalQ box_100101011111 :=
  cornerCheck_split box_100101011111 true check_1001010111110 check_1001010111111

private theorem check_10010101111 : CornerCheck form profiles criticalQ box_10010101111 :=
  cornerCheck_split box_10010101111 false check_100101011110 check_100101011111

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_split box_1001010111 false check_10010101110 check_10010101111

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw324 := cornerPower qLo qHi (1937027/8000000:ℚ) (1056174097530,1056174097549) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (937027/8000000:ℚ) (334090696292,334090696303) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (8062973/8000000:ℚ) (10125049233099,10125049233103) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (5062973/8000000:ℚ) (4842757419395,4842757419421) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw26,pw13,![pw324,pw325,pw326,pw327]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_sharp box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt50 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw27,pw51,pw221] (by decide +kernel) (gx:=gap3Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw328 := cornerPower qLo qHi (3960027/16000000:ℚ) (1093563813710,1093563813729) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (960027/16000000:ℚ) (115727057180,115727057187) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (16039973/16000000:ℚ) (10039626240420,10039626240423) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (11039973/16000000:ℚ) (5553671254325,5553671254350) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw59,pw13,![pw328,pw329,pw330,pw331]⟩

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_sharp box_100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt69 pt58 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw249,pw50,pw156] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half false false

private def pw332 := cornerPower qLo qHi (8006027/32000000:ℚ) (1112438149118,1112438149137) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (1006027/32000000:ℚ) (41546065599,41546065604) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (31993973/32000000:ℚ) (9997014986637,9997014986640) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (22993973/32000000:ℚ) (5922442922565,5922442922589) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw119,pw13,![pw332,pw333,pw334,pw335]⟩

private def pw336 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private theorem check_1001011110 : CornerCheck form profiles criticalQ box_1001011110 :=
  cornerCheck_sharp box_1001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt70 pt63 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw236,pw182,pw50,pw336] (by decide +kernel) (gx:=gap17Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1001011111 : RayRectangle := box_100101111.half false true

private def box_10010111110 : RayRectangle := box_1001011111.half true false

private def box_100101111100 : RayRectangle := box_10010111110.half false false

private def pw337 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (1248591/6400000:ℚ) (749993283226,749993283242) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (248591/6400000:ℚ) (58090083726,58090083731) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (6351409/6400000:ℚ) (9879931699941,9879931699945) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (4951409/6400000:ℚ) (6658157608189,6658157608210) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw119,pw337,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower qLo qHi (12571883/64000000:ℚ) (758194743160,758194743176) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (1571883/64000000:ℚ) (28092549196,28092549200) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (63428117/64000000:ℚ) (9858743555248,9858743555252) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (50428117/64000000:ℚ) (6854013164753,6854013164773) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw235,pw337,![pw342,pw343,pw344,pw345]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw60.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101111100 : CornerCheck form profiles criticalQ box_100101111100 :=
  cornerCheck_sharp box_100101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt72 pt66 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw126,pw17,pw336] (by decide +kernel) (gx:=gap23Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_100101111101 : RayRectangle := box_10010111110.half false true

private def pw346 := cornerPower qLo qHi (197779/1000000:ℚ) (766429077073,766429077090) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (10279/1000000:ℚ) (7063446711,7063446714) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (989721/1000000:ℚ) (9837572203588,9837572203592) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (802221/1000000:ℚ) (7051956437614,7051956437634) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw32,pw337,![pw346,pw347,pw348,pw349]⟩

private theorem check_100101111101 : CornerCheck form profiles criticalQ box_100101111101 :=
  cornerCheck_sharp box_100101111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt73 pt68 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw126,pw17,pw100] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_10010111110 : CornerCheck form profiles criticalQ box_10010111110 :=
  cornerCheck_split box_10010111110 false check_100101111100 check_100101111101

private def box_10010111111 : RayRectangle := box_1001011111.half true true

private def pw350 := cornerPower qLo qHi (2023/8000:ℚ) (1131431421094,1131431421114) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (23/8000:ℚ) (937640352,937640355) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (7977/8000:ℚ) (9954470660466,9954470660470) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (5977/8000:ℚ) (6299891629133,6299891629155) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw32,pw13,![pw350,pw351,pw352,pw353]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw174.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw174 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010111111 : CornerCheck form profiles criticalQ box_10010111111 :=
  cornerCheck_sharp box_10010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt71 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw236,pw126,pw17,pw156] (by decide +kernel) (gx:=gap18Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1001011111 : CornerCheck form profiles criticalQ box_1001011111 :=
  cornerCheck_split box_1001011111 true check_10010111110 check_10010111111

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_split box_100101111 false check_1001011110 check_1001011111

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

private def pw354 := cornerPower qLo qHi (1807063/4000000:ℚ) (2838249204443,2838249204470) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (807063/4000000:ℚ) (791059717394,791059717411) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (4192937/4000000:ℚ) (10775209202491,10775209202499) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (1192937/4000000:ℚ) (1469580460403,1469580460425) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw354,pw355,pw356,pw357]⟩

private def pw358 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_sharp box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt45 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw358,pw16,pw94] (by decide +kernel) (gx:=gap1Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw359 := cornerPower qLo qHi (3700099/8000000:ℚ) (2946002281517,2946002281544) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (700099/8000000:ℚ) (210484336201,210484336209) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (8299901/8000000:ℚ) (10600646128810,10600646128817) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (3299901/8000000:ℚ) (2457201298360,2457201298386) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw359,pw360,pw361,pw362]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_sharp box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt76 pt69 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw358,pw93,pw74,pw226] (by decide +kernel) (gx:=gap3Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def pw363 := cornerPower qLo qHi (473259/1000000:ℚ) (3055230008907,3055230008934) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (26741/1000000:ℚ) (32146636943,32146636947) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (1026741/1000000:ℚ) (10427137587643,10427137587649) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (526741/1000000:ℚ) (3620277667757,3620277667784) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw32,pw3,![pw363,pw364,pw365,pw366]⟩

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_sharp box_1001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt77 pt75 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw225,pw60,pw63,pw221] (by decide +kernel) (gx:=gap4Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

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

private def pw367 := cornerPower qLo qHi (414027/500000:ℚ) (7415254274797,7415254274815) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (585973/500000:ℚ) (12859259595555,12859259595579) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw367,pw367,pw368,pw367]⟩

private def pw369 := cornerPower qLo qHi (1742081/2000000:ℚ) (8034577252742,8034577252756) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (742081/2000000:ℚ) (2077537793999,2077537794024) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (2257919/2000000:ℚ) (12119737931533,12119737931552) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw369,pw370,pw371,pw370]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt79 pt42 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw196,pw81,pw157] (by decide +kernel) (gx:=gap0Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw372 := cornerPower qLo qHi (714027/800000:ℚ) (8351066031180,8351066031193) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (114027/800000:ℚ) (456027780508,456027780520) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (885973/800000:ℚ) (11756070453587,11756070453603) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw372,pw373,pw374,pw373]⟩

private def pw375 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt80 pt76 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw86,pw375,pw149] (by decide +kernel) (gx:=gap1Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw376 := cornerPower qLo qHi (914027/1000000:ℚ) (8672044911018,8672044911029) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (85973/1000000:ℚ) (204646282526,204646282534) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (1085973/1000000:ℚ) (11396508422027,11396508422040) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw32,pw0,![pw376,pw377,pw378,pw377]⟩

private def pw379 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_sharp box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt81 pt78 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw173,pw379,pw94] (by decide +kernel) (gx:=gap2Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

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

private def pw380 := cornerPower qLo qHi (605829/16000000:ℚ) (55788924022,55788924027) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (394171/16000000:ℚ) (28228665221,28228665226) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (15394171/16000000:ℚ) (9406546393998,9406546394005) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (16394171/16000000:ℚ) (10393270398773,10393270398779) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw59,pw32,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (297473/3200000:ℚ) (231627619834,231627619842) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (102527/3200000:ℚ) (42812633786,42812633790) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (3102527/3200000:ℚ) (9521534954165,9521534954171) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw59,pw59,![pw384,pw385,pw386,pw386]⟩

private def gap27Cap : ℚ := 4*(pw119.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw119 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_sharp box_1100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt57 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw126,pw62,pw51] (by decide +kernel) (gx:=gap27Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw387 := cornerPower qLo qHi (786669/8000000:ℚ) (253203976147,253203976157) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (713331/8000000:ℚ) (216824387233,216824387242) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (7713331/8000000:ℚ) (9438032858599,9438032858605) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (8213331/8000000:ℚ) (10425936434719,10425936434725) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw26,pw59,![pw387,pw388,pw389,pw390]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_sharp box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt35 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw121,pw132,pw62,pw205] (by decide +kernel) (gx:=gap16Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def pw391 := cornerPower qLo qHi (2888757/32000000:ℚ) (221107463408,221107463416) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (111243/32000000:ℚ) (1266985683,1266985686) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (31111243/32000000:ℚ) (9563387721682,9563387721688) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (30111243/32000000:ℚ) (9080781769128,9080781769137) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw119,pw59,![pw391,pw392,pw393,pw394]⟩

private def pw395 := cornerPower qLo qHi (4651829/32000000:ℚ) (470492084971,470492084984) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (348171/32000000:ℚ) (7729513706,7729513709) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (31348171/32000000:ℚ) (9679077512389,9679077512394) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (28348171/32000000:ℚ) (8252612478145,8252612478159) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw119,pw26,![pw395,pw396,pw397,pw398]⟩

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_sharp box_11000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt68 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw245,pw62,pw30] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw399 := cornerPower qLo qHi (2368901/16000000:ℚ) (484348311695,484348311708) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (631099/16000000:ℚ) (59521929642,59521929647) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (15631099/16000000:ℚ) (9637038336051,9637038336056) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (14631099/16000000:ℚ) (8678311769064,8678311769075) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw59,pw26,![pw399,pw400,pw401,pw402]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_sharp box_11000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt87 pt84 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw126,pw62,pw62] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw403 := cornerPower qLo qHi (1227437/8000000:ℚ) (512503277615,512503277628) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (772563/8000000:ℚ) (246045642152,246045642161) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (7772563/8000000:ℚ) (9553162780918,9553162780924) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw403,pw404,pw405,pw405]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_sharp box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw121,pw62,pw51] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw406 := cornerPower qLo qHi (131341/800000:ℚ) (570553404120,570553404134) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (168659/800000:ℚ) (848081938037,848081938054) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (768659/800000:ℚ) (9386225035205,9386225035212) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (868659/800000:ℚ) (11394026039753,11394026039766) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw406,pw407,pw408,pw409]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_sharp box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt89 pt36 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw105,pw62,pw107] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half false false

private def box_11000010000 : RayRectangle := box_1100001000.half true false

private def pw410 := cornerPower qLo qHi (6414901/32000000:ℚ) (782995996303,782995996319) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (585099/32000000:ℚ) (17597905617,17597905621) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (31585099/32000000:ℚ) (9795279917212,9795279917216) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (26585099/32000000:ℚ) (7454044486406,7454044486423) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw119,pw337,![pw410,pw411,pw412,pw413]⟩

private theorem check_11000010000 : CornerCheck form profiles criticalQ box_11000010000 :=
  cornerCheck_sharp box_11000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt74 pt87 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw245,pw17,pw196] (by decide +kernel) (gx:=gap14Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_11000010001 : RayRectangle := box_1100001000.half true true

private def pw414 := cornerPower qLo qHi (8177973/32000000:ℚ) (1150543103530,1150543103550) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (822027/32000000:ℚ) (30164168545,30164168549) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (31822027/32000000:ℚ) (9911993336692,9911993336696) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (24822027/32000000:ℚ) (6685878071858,6685878071879) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw119,pw13,![pw414,pw415,pw416,pw417]⟩

private theorem check_11000010001 : CornerCheck form profiles criticalQ box_11000010001 :=
  cornerCheck_sharp box_11000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt75 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw236,pw245,pw17,pw336] (by decide +kernel) (gx:=gap14Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_split box_1100001000 true check_11000010000 check_11000010001

private def box_1100001001 : RayRectangle := box_110000100.half false true

private def pw418 := cornerPower qLo qHi (4131973/16000000:ℚ) (1169772678168,1169772678188) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (868027/16000000:ℚ) (98648948886,98648948892) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (15868027/16000000:ℚ) (9869583090386,9869583090390) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (12868027/16000000:ℚ) (7080270291553,7080270291573) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw59,pw13,![pw418,pw419,pw420,pw421]⟩

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_sharp box_1100001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt92 pt88 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw236,pw120,pw17,pw127] (by decide +kernel) (gx:=gap15Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 false check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw422 := cornerPower qLo qHi (2108973/8000000:ℚ) (1208583469093,1208583469113) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (891027/8000000:ℚ) (308471563546,308471563556) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (7891027/8000000:ℚ) (9784964131898,9784964131902) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (6891027/8000000:ℚ) (7893777193119,7893777193135) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw26,pw13,![pw422,pw423,pw424,pw425]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_sharp box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt93 pt89 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw236,pw60,pw17,pw62] (by decide +kernel) (gx:=gap16Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw426 := cornerPower qLo qHi (1097473/4000000:ℚ) (1287597780576,1287597780597) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (902527/4000000:ℚ) (944416536204,944416536222) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (3902527/4000000:ℚ) (9616534479788,9616534479794) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw426,pw427,pw428,pw428]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_sharp box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt94 pt90 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw93,pw17,pw205] (by decide +kernel) (gx:=gap11Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw429 := cornerPower qLo qHi (371339/2000000:ℚ) (693395824018,693395824033) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (878661/2000000:ℚ) (2715424250743,2715424250770) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (1878661/2000000:ℚ) (9055620656406,9055620656415) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (2628661/2000000:ℚ) (15422057487952,15422057488000) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw429,pw430,pw431,pw432]⟩

private def pw433 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_sharp box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt90 pt37 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw174,pw79,pw73,pw433] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw434 := cornerPower qLo qHi (591723/2000000:ℚ) (1451092290010,1451092290032) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (908277/2000000:ℚ) (2861912452000,2861912452027) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (1908277/2000000:ℚ) (9282925511959,9282925511966) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (2408277/2000000:ℚ) (13423604121663,13423604121693) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw434,pw435,pw436,pw437]⟩

private def pw438 := cornerPower (2-qHi) (2-qLo) (64/85:ℚ) (8888965357682,8888965357712) (by decide +kernel)

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_sharp box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw358,pw62,pw438] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def pw439 := cornerPower qLo qHi (7658117/16000000:ℚ) (3110392476060,3110392476088) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (1341883/16000000:ℚ) (196760498264,196760498273) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (16341883/16000000:ℚ) (10340780191344,10340780191349) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (9341883/16000000:ℚ) (4262036377647,4262036377674) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw59,pw3,![pw439,pw440,pw441,pw442]⟩

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_sharp box_11001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt78 pt93 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw225,pw132,pw51,pw156] (by decide +kernel) (gx:=gap27Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw443 := cornerPower qLo qHi (774409/1600000:ℚ) (3165918393537,3165918393564) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (225591/1600000:ℚ) (448246323610,448246323622) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (1625591/1600000:ℚ) (10254688146139,10254688146144) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (1025591/1600000:ℚ) (4941640856630,4941640856656) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw443,pw444,pw445,pw446]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_sharp box_11001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt98 pt94 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw225,pw140,pw51,pw40] (by decide +kernel) (gx:=gap16Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw447 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (2990509/8000000:ℚ) (2102201787661,2102201787686) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (1009491/8000000:ℚ) (375957252802,375957252813) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (8009491/8000000:ℚ) (10018810122503,10018810122506) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (6009491/8000000:ℚ) (6354256870985,6354256871008) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw26,pw447,![pw448,pw449,pw450,pw451]⟩

private def pw452 := cornerPower qLo qHi (1538241/4000000:ℚ) (2198791877536,2198791877562) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (961759/4000000:ℚ) (1044523333720,1044523333739) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (3961759/4000000:ℚ) (9848897881946,9848897881950) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (3461759/4000000:ℚ) (7952849113539,7952849113555) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw13,pw447,![pw452,pw453,pw454,pw455]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_sharp box_11001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt100 pt95 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw27,pw50,pw62] (by decide +kernel) (gx:=gap11Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw456 := cornerPower qLo qHi (1979009/4000000:ℚ) (3278053884969,3278053884997) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (1020991/4000000:ℚ) (1148304021127,1148304021146) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (4020991/4000000:ℚ) (10083302439604,10083302439607) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (3020991/4000000:ℚ) (6408794324748,6408794324770) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw456,pw457,pw458,pw459]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw149.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw149 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_sharp box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt99 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw236,pw51,pw40] (by decide +kernel) (gx:=gap11Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw460 := cornerPower qLo qHi (812107/2000000:ℚ) (2396730166654,2396730166680) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (937893/2000000:ℚ) (3011221906917,3011221906944) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (1937893/2000000:ℚ) (9512303404133,9512303404139) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (2187893/2000000:ℚ) (11529416528767,11529416528781) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw3,pw447,![pw460,pw461,pw462,pw463]⟩

private def pw464 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_sharp box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt101 pt97 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw164,pw225,pw17,pw464] (by decide +kernel) (gx:=gap12Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def pw465 := cornerPower qLo qHi (632491/1600000:ℚ) (2296974041045,2296974041071) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (567509/1600000:ℚ) (1934343158017,1934343158042) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (1567509/1600000:ℚ) (9680060682866,9680060682872) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw447,pw447,![pw465,pw466,pw467,pw467]⟩

private def pw468 := cornerPower qLo qHi (4043991/8000000:ℚ) (3391623352026,3391623352053) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (2956009/8000000:ℚ) (2063893111946,2063893111971) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (7956009/8000000:ℚ) (9912985173244,9912985173247) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (6956009/8000000:ℚ) (8012083417772,8012083417787) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw447,pw3,![pw468,pw469,pw470,pw471]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_sharp box_11001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt102 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw149,pw50,pw62] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw472 := cornerPower qLo qHi (1032491/2000000:ℚ) (3506614061120,3506614061148) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (967509/2000000:ℚ) (3163315284660,3163315284687) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (1967509/2000000:ℚ) (9743741123994,9743741123999) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw472,pw473,pw474,pw474]⟩

private theorem check_11001111 : CornerCheck form profiles criticalQ box_11001111 :=
  cornerCheck_sharp box_11001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt105 pt103 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw225,pw17,pw379] (by decide +kernel) (gx:=gap29Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_split box_1100111 false check_11001110 check_11001111

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half true false

private def pw475 := cornerPower qLo qHi (14291/62500:ℚ) (964558237131,964558237150) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (112043/125000:ℚ) (8407641914117,8407641914130) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (110709/62500:ℚ) (24748609441768,24748609441922) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw475,pw476,pw476,pw477]⟩

private def pw478 := cornerPower (2-qHi) (2-qLo) (64/121:ℚ) (7677121042238,7677121042293) (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_sharp box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt96 pt38 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw28,pw30,pw478] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half true true

private def pw479 := cornerPower qLo qHi (10589/31250:ℚ) (1799183390506,1799183390529) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (56947/62500:ℚ) (8628851307735,8628851307747) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (51911/31250:ℚ) (22353245694521,22353245694644) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw479,pw480,pw480,pw481]⟩

private def pw482 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw483 := cornerPower (2-qHi) (2-qLo) (32/57:ℚ) (7869366531100,7869366531151) (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_sharp box_110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt97 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw482,pw127,pw73,pw483] (by decide +kernel) (gx:=gap8Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw484 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (1269419/4000000:ℚ) (1621688815410,1621688815433) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (2730581/4000000:ℚ) (5460160485601,5460160485626) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (3730581/4000000:ℚ) (8953683954594,8953683954603) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (5730581/4000000:ℚ) (17679660768926,17679660768996) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw484,pw13,![pw485,pw486,pw487,pw488]⟩

private def pw489 := cornerPower qLo qHi (430191/800000:ℚ) (3740810139738,3740810139766) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (569809/800000:ℚ) (5840349596208,5840349596232) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (769809/800000:ℚ) (9408492154576,9408492154582) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (969809/800000:ℚ) (13567407798265,13567407798296) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw484,pw3,![pw489,pw490,pw491,pw492]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw493 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private def pw494 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_sharp box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt106 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw493,pw494,pw62,pw433] (by decide +kernel) (gx:=gap30Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def pw495 := cornerPower qLo qHi (8738/15625:ℚ) (3980547473766,3980547473794) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (29399/31250:ℚ) (9077595254801,9077595254810) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (22512/15625:ℚ) (17838799676310,17838799676382) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw495,pw496,pw496,pw497]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw221.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw221 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw498 := cornerPower (2-qHi) (2-qLo) (64/107:ℚ) (8079082658196,8079082658243) (by decide +kernel)

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_sharp box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt110 pt108 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw30,pw73,pw498] (by decide +kernel) (gx:=gap31Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw499 := cornerPower qLo qHi (7398189/8000000:ℚ) (8834204290164,8834204290174) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (1601811/8000000:ℚ) (781515199214,781515199230) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (8601811/8000000:ℚ) (11218277391093,11218277391104) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw499,pw500,pw501,pw500]⟩

private def pw502 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_sharp box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt82 pt99 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw173,pw205,pw502] (by decide +kernel) (gx:=gap10Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half false true

private def box_1110010 : RayRectangle := box_111001.half true false

private def pw503 := cornerPower qLo qHi (5635117/8000000:ℚ) (5738379067281,5738379067306) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (1364883/8000000:ℚ) (606397521777,606397521791) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (8364883/8000000:ℚ) (10732491162751,10732491162759) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (3364883/8000000:ℚ) (2534334140862,2534334140889) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw26,pw484,![pw503,pw504,pw505,pw506]⟩

private def pw507 := cornerPower qLo qHi (572109/800000:ℚ) (5877757941654,5877757941678) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (227891/800000:ℚ) (1366533844850,1366533844871) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (827891/800000:ℚ) (10558185143867,10558185143873) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (427891/800000:ℚ) (3709160336483,3709160336511) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw13,pw484,![pw507,pw508,pw509,pw510]⟩

private def pw511 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_sharp box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt113 pt102 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw494,pw106,pw63,pw511] (by decide +kernel) (gx:=gap11Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half true true

private def pw512 := cornerPower qLo qHi (3742081/4000000:ℚ) (8997469759767,8997469759776) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (1257919/4000000:ℚ) (1598465423759,1598465423781) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (4257919/4000000:ℚ) (11041085370061,11041085370071) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw512,pw513,pw514,pw513]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_sharp box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt112 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw87,pw16,pw493] (by decide +kernel) (gx:=gap11Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 true check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw515 := cornerPower qLo qHi (5807063/8000000:ℚ) (6018367453451,6018367453475) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (3192937/8000000:ℚ) (2332163709589,2332163709615) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (8192937/8000000:ℚ) (10384934766406,10384934766412) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (5192937/8000000:ℚ) (5041260025359,5041260025386) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw447,pw484,![pw515,pw516,pw517,pw518]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_sharp box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt114 pt105 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw164,pw63,pw40] (by decide +kernel) (gx:=gap28Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw519 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (4925527/8000000:ℚ) (4636046734546,4636046734573) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (3074473/8000000:ℚ) (2196516540636,2196516540661) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (8074473/8000000:ℚ) (10147947355154,10147947355158) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (6074473/8000000:ℚ) (6463503605456,6463503605478) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw447,pw519,![pw520,pw521,pw522,pw523]⟩

private def pw524 := cornerPower qLo qHi (10023/16000:ℚ) (4764955477348,4764955477375) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (7977/16000:ℚ) (3318156886820,3318156886848) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (15977/16000:ℚ) (9977225745234,9977225745237) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (13977/16000:ℚ) (8071479790585,8071479790600) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw3,pw519,![pw524,pw525,pw526,pw527]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_sharp box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt117 pt106 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw226,pw14,pw50,pw62] (by decide +kernel) (gx:=gap29Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw528 := cornerPower qLo qHi (1473259/2000000:ℚ) (6160200007513,6160200007536) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (1026741/2000000:ℚ) (3475712529213,3475712529241) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (2026741/2000000:ℚ) (10212744614002,10212744614006) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (1526741/2000000:ℚ) (6518384331062,6518384331084) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw3,pw484,![pw528,pw529,pw530,pw531]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw75.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_sharp box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt116 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw221,pw99,pw51,pw40] (by decide +kernel) (gx:=gap29Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw532 := cornerPower qLo qHi (1914027/2000000:ℚ) (9327297889802,9327297889809) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (1085973/2000000:ℚ) (3798836140677,3798836140705) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (2085973/2000000:ℚ) (10689835783561,10689835783569) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw532,pw533,pw534,pw533]⟩

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt115 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw493,pw16,pw511] (by decide +kernel) (gx:=gap12Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def box_11110000 : RayRectangle := box_1111000.half false false

private def pw535 := cornerPower qLo qHi (4215937/8000000:ℚ) (3623013656139,3623013656167) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (4784063/8000000:ℚ) (4426788925392,4426788925420) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (7784063/8000000:ℚ) (9575575142400,9575575142406) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (8784063/8000000:ℚ) (11597332890975,11597332890989) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw519,pw3,![pw535,pw536,pw537,pw538]⟩

private def pw539 := cornerPower qLo qHi (5097473/8000000:ℚ) (4895164392166,4895164392193) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (4902527/8000000:ℚ) (4601781950527,4601781950554) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (7902527/8000000:ℚ) (9807575538570,9807575538574) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw519,pw519,![pw539,pw540,pw541,pw541]⟩

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_sharp box_11110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt118 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw226,pw75,pw17,pw379] (by decide +kernel) (gx:=gap32Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11110001 : RayRectangle := box_1111000.half false true

private def pw542 := cornerPower qLo qHi (2591723/4000000:ℚ) (5026664331949,5026664331976) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (2908277/4000000:ℚ) (6033965156070,6033965156094) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (3908277/4000000:ℚ) (9639001557663,9639001557668) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (4408277/4000000:ℚ) (11665396362677,11665396362692) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw484,pw519,![pw542,pw543,pw544,pw545]⟩

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_sharp box_11110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt122 pt110 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw502,pw64,pw17,pw464] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def pw546 := cornerPower qLo qHi (5979009/8000000:ℚ) (6303248166159,6303248166182) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (5020991/8000000:ℚ) (4779266231123,4779266231149) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (8020991/8000000:ℚ) (10041619338861,10041619338864) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (7020991/8000000:ℚ) (8131037918825,8131037918839) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw519,pw484,![pw546,pw547,pw548,pw549]⟩

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_sharp box_11110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt119 pt122 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw221,pw226,pw50,pw17] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw550 := cornerPower qLo qHi (3032491/4000000:ℚ) (6447504643704,6447504643726) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (2967509/4000000:ℚ) (6229901313806,6229901313829) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (3967509/4000000:ℚ) (9871563663533,9871563663537) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw484,pw484,![pw550,pw551,pw552,pw552]⟩

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_sharp box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt124 pt123 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw511,pw221,pw50,pw379] (by decide +kernel) (gx:=gap33Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw553 := cornerPower qLo qHi (41839/62500:ℚ) (5293501768453,5293501768479) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (119447/125000:ℚ) (9305101939225,9305101939233) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (83161/62500:ℚ) (15725275049871,15725275049922) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw0,pw519,![pw553,pw554,pw554,pw555]⟩

private def pw556 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw557 := cornerPower (2-qHi) (2-qLo) (64/93:ℚ) (8563241246963,8563241247000) (by decide +kernel)

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_sharp box_1111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt123 pt111 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw556,pw73,pw62,pw557] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def pw558 := cornerPower qLo qHi (24363/31250:ℚ) (6739614141582,6739614141603) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (60649/62500:ℚ) (9534680365323,9534680365329) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (38137/31250:ℚ) (13711776227908,13711776227940) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw0,pw484,![pw558,pw559,pw559,pw560]⟩

private def pw561 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw562 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_sharp box_1111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt125 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw561,pw62,pw17,pw562] (by decide +kernel) (gx:=gap31Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw563 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (1693643/2000000:ℚ) (7683389166467,7683389166484) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (1056357/2000000:ℚ) (3635949435431,3635949435459) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (2056357/2000000:ℚ) (10450285339253,10450285339259) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (1306357/2000000:ℚ) (5091344307848,5091344307874) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw3,pw563,![pw564,pw565,pw566,pw567]⟩

private def pw568 := cornerPower qLo qHi (1372109/1600000:ℚ) (7838505753523,7838505753539) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (1027891/1600000:ℚ) (4959217198319,4959217198346) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (1627891/1600000:ℚ) (10277693962443,10277693962448) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (1227891/1600000:ℚ) (6573436122400,6573436122421) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw519,pw563,![pw568,pw569,pw570,pw571]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw221.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw221 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_sharp box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt128 pt124 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw502,pw51,pw196] (by decide +kernel) (gx:=gap32Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def box_111110010 : RayRectangle := box_11111001.half true false

private def pw572 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (6419777/8000000:ℚ) (7055455601593,7055455601613) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (5080223/8000000:ℚ) (4868934882390,4868934882417) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (8080223/8000000:ℚ) (10159403573768,10159403573772) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (6580223/8000000:ℚ) (7336973022319,7336973022338) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw519,pw572,![pw573,pw574,pw575,pw576]⟩

private def pw577 := cornerPower qLo qHi (26023/32000:ℚ) (7205797775431,7205797775450) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (23977/32000:ℚ) (6328733551898,6328733551920) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (31977/32000:ℚ) (9988610477082,9988610477085) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (29977/32000:ℚ) (9016699456341,9016699456350) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw484,pw572,![pw577,pw578,pw579,pw580]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw221.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw221 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110010 : CornerCheck form profiles criticalQ box_111110010 :=
  cornerCheck_sharp box_111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt130 pt125 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw221,pw50,pw17] (by decide +kernel) (gx:=gap33Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_111110011 : RayRectangle := box_11111001.half true true

private def pw581 := cornerPower qLo qHi (3473259/4000000:ℚ) (7994763616267,7994763616282) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (3026741/4000000:ℚ) (6428138729793,6428138729815) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (4026741/4000000:ℚ) (10106165696557,10106165696561) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (3526741/4000000:ℚ) (8190757491389,8190757491403) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw484,pw563,![pw581,pw582,pw583,pw584]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw156.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110011 : CornerCheck form profiles criticalQ box_111110011 :=
  cornerCheck_sharp box_111110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt129 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw511,pw51,pw15] (by decide +kernel) (gx:=gap33Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_split box_11111001 true check_111110010 check_111110011

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw585 := cornerPower qLo qHi (3914027/4000000:ℚ) (9661487979442,9661487979447) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (3085973/4000000:ℚ) (6628658603147,6628658603168) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (4085973/4000000:ℚ) (10342795148208,10342795148213) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw484,pw0,![pw585,pw586,pw587,pw586]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw40.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_sharp box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt120 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw561,pw63,pw196] (by decide +kernel) (gx:=gap30Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw588 := cornerPower qLo qHi (1230191/1600000:ℚ) (6592962301223,6592962301244) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (1369809/1600000:ℚ) (7817690654952,7817690654968) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (1569809/1600000:ℚ) (9702582382750,9702582382755) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (1769809/1600000:ℚ) (11733606718626,11733606718641) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw563,pw484,![pw588,pw589,pw590,pw591]⟩

private def pw592 := cornerPower qLo qHi (6591723/8000000:ℚ) (7357306657393,7357306657411) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (6908277/8000000:ℚ) (7925119196136,7925119196152) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (7908277/8000000:ℚ) (9818888463738,9818888463742) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (8408277/8000000:ℚ) (10820869804675,10820869804684) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw563,pw572,![pw592,pw593,pw594,pw595]⟩

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_sharp box_111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt131 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw40,pw17,pw379] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def box_1111110010 : RayRectangle := box_111111001.half false false

private def pw596 := cornerPower qLo qHi (13097473/16000000:ℚ) (7281406776913,7281406776931) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (12902527/16000000:ℚ) (7110380673022,7110380673042) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (15902527/16000000:ℚ) (9903615285622,9903615285625) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw572,pw572,![pw596,pw597,pw598,pw598]⟩

private def pw599 := cornerPower qLo qHi (13979009/16000000:ℚ) (8073318683265,8073318683279) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (13020991/16000000:ℚ) (7214130332640,7214130332659) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (16020991/16000000:ℚ) (10020801694864,10020801694867) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (15020991/16000000:ℚ) (9047698384181,9047698384190) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw572,pw563,![pw599,pw600,pw601,pw602]⟩

private theorem check_1111110010 : CornerCheck form profiles criticalQ box_1111110010 :=
  cornerCheck_sharp box_1111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt132 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw157,pw50,pw17] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1111110011 : RayRectangle := box_111111001.half false true

private def pw603 := cornerPower qLo qHi (7032491/8000000:ℚ) (8152156870759,8152156870773) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (6967509/8000000:ℚ) (8033087903877,8033087903891) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (7967509/8000000:ℚ) (9935705237351,9935705237354) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw563,pw563,![pw603,pw604,pw605,pw605]⟩

private theorem check_1111110011 : CornerCheck form profiles criticalQ box_1111110011 :=
  cornerCheck_sharp box_1111110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt137 pt135 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw196,pw40,pw50,pw74] (by decide +kernel) (gx:=gap36Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_split box_111111001 false check_1111110010 check_1111110011

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw606 := cornerPower qLo qHi (55613/62500:ℚ) (8310679735218,8310679735231) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (123149/125000:ℚ) (9766317352054,9766317352059) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (69387/62500:ℚ) (11801963734743,11801963734760) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw0,pw563,![pw606,pw607,pw607,pw608]⟩

private def pw609 := cornerPower (2-qHi) (2-qLo) (64/79:ℚ) (9163175764539,9163175764562) (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_sharp box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt138 pt127 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw196,pw17,pw17,pw609] (by decide +kernel) (gx:=gap37Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def box_1111111000 : RayRectangle := box_111111100.half false false

private def pw610 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (3693643/4000000:ℚ) (8813578065567,8813578065578) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (3056357/4000000:ℚ) (6528114514008,6528114514030) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (4056357/4000000:ℚ) (10224227766664,10224227766668) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (3306357/4000000:ℚ) (7394475253810,7394475253828) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw484,pw610,![pw611,pw612,pw613,pw614]⟩

private def pw615 := cornerPower qLo qHi (2972109/3200000:ℚ) (8895002798651,8895002798661) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (2627891/3200000:ℚ) (7318433619522,7318433619540) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (3227891/3200000:ℚ) (10138496081844,10138496081848) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (2827891/3200000:ℚ) (8220677722630,8220677722644) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw572,pw610,![pw615,pw616,pw617,pw618]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw40.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_sharp box_1111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt140 pt137 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw157,pw50,pw30] (by decide +kernel) (gx:=gap35Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def pw619 := cornerPower qLo qHi (7473259/8000000:ℚ) (8976703556791,8976703556800) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (7026741/8000000:ℚ) (8141594867506,8141594867521) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (8026741/8000000:ℚ) (10053031124400,10053031124404) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (7526741/8000000:ℚ) (9078736559721,9078736559730) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw563,pw610,![pw619,pw620,pw621,pw622]⟩

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_sharp box_1111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt141 pt138 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw196,pw50,pw17] (by decide +kernel) (gx:=gap36Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw623 := cornerPower qLo qHi (7914027/8000000:ℚ) (9830206201523,9830206201527) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (7085973/8000000:ℚ) (8250638199208,8250638199222) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (8085973/8000000:ℚ) (10170864562227,10170864562231) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw563,pw0,![pw623,pw624,pw625,pw624]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw15.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_sharp box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt133 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw196,pw51,pw30] (by decide +kernel) (gx:=gap34Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def box_11111111000 : RayRectangle := box_1111111100.half true false

private def pw626 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (58023/64000:ℚ) (8560765930746,8560765930758) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (55977/64000:ℚ) (8087274222224,8087274222238) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (63977/64000:ℚ) (9994304639746,9994304639749) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (61977/64000:ℚ) (9503655534261,9503655534267) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw563,pw626,![pw627,pw628,pw629,pw630]⟩

private def pw631 := cornerPower qLo qHi (2830191/3200000:ℚ) (8231277459196,8231277459210) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (2969809/3200000:ℚ) (8884095182057,8884095182067) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (3169809/3200000:ℚ) (9850876922169,9850876922173) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (3369809/3200000:ℚ) (10854025070899,10854025070908) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw610,pw563,![pw631,pw632,pw633,pw634]⟩

private def pw635 := cornerPower qLo qHi (14591723/16000000:ℚ) (8641323264447,8641323264459) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (14908277/16000000:ℚ) (8940328820122,8940328820132) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (15908277/16000000:ℚ) (9909291520789,9909291520792) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (16408277/16000000:ℚ) (10407447743648,10407447743654) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw610,pw626,![pw635,pw636,pw637,pw638]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw40.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_sharp box_11111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt144 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw15,pw17,pw74] (by decide +kernel) (gx:=gap38Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_11111111001 : RayRectangle := box_1111111100.half true true

private def pw639 := cornerPower qLo qHi (15032491/16000000:ℚ) (9058679679911,9058679679920) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (14967509/16000000:ℚ) (8996693303670,8996693303680) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (15967509/16000000:ℚ) (9967833486264,9967833486267) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw610,pw610,![pw639,pw640,pw641,pw641]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw28.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_sharp box_11111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt142 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw15,pw50,pw51] (by decide +kernel) (gx:=gap38Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 true check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def pw642 := cornerPower qLo qHi (118113/125000:ℚ) (9140930513288,9140930513297) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (248149/250000:ℚ) (9882903763868,9882903763872) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (131887/125000:ℚ) (10887217757959,10887217757968) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw0,pw610,![pw642,pw643,pw643,pw644]⟩

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_sharp box_1111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt147 pt139 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw17,pw17,pw212] (by decide +kernel) (gx:=gap39Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def box_11111111100 : RayRectangle := box_1111111110.half true false

private def box_111111111000 : RayRectangle := box_11111111100.half false false

private def pw645 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (7693643/8000000:ℚ) (9399879247261,9399879247268) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (7056357/8000000:ℚ) (8196049604457,8196049604471) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (8056357/8000000:ℚ) (10111884496495,10111884496499) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (7306357/8000000:ℚ) (8661034255024,8661034255036) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw563,pw645,![pw646,pw647,pw648,pw649]⟩

private def pw650 := cornerPower qLo qHi (29979009/32000000:ℚ) (9017657238773,9017657238783) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (29020991/32000000:ℚ) (8565205235447,8565205235459) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (32020991/32000000:ℚ) (10010398853248,10010398853251) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (31020991/32000000:ℚ) (9519453651910,9519453651916) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw626,pw610,![pw650,pw651,pw652,pw653]⟩

private def pw654 := cornerPower qLo qHi (6172109/6400000:ℚ) (9441534128485,9441534128492) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (5827891/6400000:ℚ) (8620686816350,8620686816361) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (6427891/6400000:ℚ) (10069160158536,10069160158540) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (6027891/6400000:ℚ) (9094270354381,9094270354390) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw626,pw645,![pw654,pw655,pw656,pw657]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw15.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111000 : CornerCheck form profiles criticalQ box_111111111000 :=
  cornerCheck_sharp box_111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt149 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw127,pw50,pw62] (by decide +kernel) (gx:=gap40Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111111111001 : RayRectangle := box_11111111100.half false true

private def pw658 := cornerPower qLo qHi (15473259/16000000:ℚ) (9483256946766,9483256946772) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (15026741/16000000:ℚ) (9053188417542,9053188417551) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (16026741/16000000:ℚ) (10026502622285,10026502622288) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (15526741/16000000:ℚ) (9535261451756,9535261451762) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw610,pw645,![pw658,pw659,pw660,pw661]⟩

private theorem check_111111111001 : CornerCheck form profiles criticalQ box_111111111001 :=
  cornerCheck_sharp box_111111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt151 pt147 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw30,pw50,pw17] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_11111111100 : CornerCheck form profiles criticalQ box_11111111100 :=
  cornerCheck_split box_11111111100 false check_111111111000 check_111111111001

private def box_11111111101 : RayRectangle := box_1111111110.half true true

private def pw662 := cornerPower qLo qHi (15914027/16000000:ℚ) (9914968956226,9914968956230) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (15085973/16000000:ℚ) (9109813947781,9109813947790) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (16085973/16000000:ℚ) (10085298733574,10085298733578) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw610,pw0,![pw662,pw663,pw664,pw663]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw73.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111101 : CornerCheck form profiles criticalQ box_11111111101 :=
  cornerCheck_sharp box_11111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt143 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw30,pw50,pw62] (by decide +kernel) (gx:=gap38Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_split box_1111111110 true check_11111111100 check_11111111101

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def box_111111111100 : RayRectangle := box_11111111110.half false false

private def box_1111111111000 : RayRectangle := box_111111111100.half true false

private def pw665 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (122023/128000:ℚ) (9270071171257,9270071171264) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (119977/128000:ℚ) (9024924545216,9024924545225) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (127977/128000:ℚ) (9997152170185,9997152170188) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (125977/128000:ℚ) (9750662123343,9750662123348) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw610,pw665,![pw666,pw667,pw668,pw669]⟩

private def pw670 := cornerPower qLo qHi (6030191/6400000:ℚ) (9099770798531,9099770798540) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (6169809/6400000:ℚ) (9435958312041,9435958312048) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (6369809/6400000:ℚ) (9925335098143,9925335098147) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (6569809/6400000:ℚ) (10423784245313,10423784245319) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw645,pw610,![pw670,pw671,pw672,pw673]⟩

private def pw674 := cornerPower qLo qHi (30591723/32000000:ℚ) (9311513116371,9311513116379) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (30908277/32000000:ℚ) (9464690151863,9464690151869) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (31908277/32000000:ℚ) (9954607628257,9954607628261) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (32408277/32000000:ℚ) (10202973208690,10202973208694) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw645,pw665,![pw674,pw675,pw676,pw677]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw15.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_sharp box_1111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt154 pt155 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw73,pw17,pw51] (by decide +kernel) (gx:=gap42Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111111111001 : RayRectangle := box_111111111100.half true true

private def pw678 := cornerPower qLo qHi (31032491/32000000:ℚ) (9525047623707,9525047623713) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (30967509/32000000:ℚ) (9493454218449,9493454218455) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (31967509/32000000:ℚ) (9983911962047,9983911962050) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw645,pw645,![pw678,pw679,pw680,pw680]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) pw30.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_sharp box_1111111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt152 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw73,pw50,pw50] (by decide +kernel) (gx:=gap42Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 true check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half false true

private def pw681 := cornerPower qLo qHi (243113/250000:ℚ) (9566906081219,9566906081225) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (498149/500000:ℚ) (9941388252411,9941388252414) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (256887/250000:ℚ) (10440130201794,10440130201800) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw0,pw645,![pw681,pw682,pw682,pw683]⟩

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_sharp box_111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt157 pt148 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw17,pw17,pw74] (by decide +kernel) (gx:=gap43Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 false check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def box_1111111111100 : RayRectangle := box_111111111110.half true false

private def pw684 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (15693643/16000000:ℚ) (9698226354787,9698226354792) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (15056357/16000000:ℚ) (9081484893941,9081484893950) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (16056357/16000000:ℚ) (10055884818186,10055884818190) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (15306357/16000000:ℚ) (9321641860104,9321641860111) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw610,pw684,![pw685,pw686,pw687,pw688]⟩

private def pw689 := cornerPower qLo qHi (31473259/32000000:ℚ) (9740363710922,9740363710927) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (31026741/32000000:ℚ) (9522250486201,9522250486207) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (32026741/32000000:ℚ) (10013248075043,10013248075046) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (31526741/32000000:ℚ) (9766610478975,9766610478979) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw645,pw684,![pw689,pw690,pw691,pw692]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw73.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111100 : CornerCheck form profiles criticalQ box_1111111111100 :=
  cornerCheck_sharp box_1111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt159 pt157 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw62,pw50,pw17] (by decide +kernel) (gx:=gap42Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111111111101 : RayRectangle := box_111111111110.half true true

private def pw693 := cornerPower qLo qHi (31914027/32000000:ℚ) (9957450979540,9957450979543) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (31085973/32000000:ℚ) (9551078929592,9551078929598) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (32085973/32000000:ℚ) (10042615942837,10042615942840) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw645,pw0,![pw693,pw694,pw695,pw694]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw62.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111101 : CornerCheck form profiles criticalQ box_1111111111101 :=
  cornerCheck_sharp box_1111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt153 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw62,pw50,pw17] (by decide +kernel) (gx:=gap42Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_split box_111111111110 true check_1111111111100 check_1111111111101

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def box_11111111111100 : RayRectangle := box_1111111111110.half false false

private def box_111111111111000 : RayRectangle := box_11111111111100.half true false

private def pw696 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (250023/256000:ℚ) (9632483624598,9632483624604) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (247977/256000:ℚ) (9507848328776,9507848328782) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (255977/256000:ℚ) (9998576047671,9998576047674) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (253977/256000:ℚ) (9875040619115,9875040619119) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw645,pw696,![pw697,pw698,pw699,pw700]⟩

private def pw701 := cornerPower qLo qHi (12430191/12800000:ℚ) (9545968384760,9545968384766) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (12569809/12800000:ℚ) (9716468547526,9716468547531) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (12769809/12800000:ℚ) (9962641733731,9962641733734) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (12969809/12800000:ℚ) (10211080700948,10211080700952) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw684,pw645,![pw701,pw702,pw703,pw704]⟩

private def pw705 := cornerPower qLo qHi (62591723/64000000:ℚ) (9653491107862,9653491107867) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (62908277/64000000:ℚ) (9730986482118,9730986482123) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (63908277/64000000:ℚ) (9977294286778,9977294286781) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (64408277/64000000:ℚ) (10101298446839,10101298446843) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw684,pw696,![pw705,pw706,pw707,pw708]⟩

private def pw709 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (125/128:ℚ) pw73.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111000 : CornerCheck form profiles criticalQ box_111111111111000 :=
  cornerCheck_sharp box_111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt157 pt162 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw62,pw17,pw50] (by decide +kernel) (gx:=gap46Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111111111111001 : RayRectangle := box_11111111111100.half true true

private def pw710 := cornerPower qLo qHi (63032491/64000000:ℚ) (9761457663129,9761457663133) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (62967509/64000000:ℚ) (9745512415073,9745512415078) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (63967509/64000000:ℚ) (9991954786004,9991954786007) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw684,pw684,![pw710,pw711,pw712,pw712]⟩

private def pw713 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap49Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (63/64:ℚ) pw713.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw713 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111001 : CornerCheck form profiles criticalQ box_111111111111001 :=
  cornerCheck_sharp box_111111111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt160 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw62,pw50,pw50] (by decide +kernel) (gx:=gap46Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_split box_11111111111100 true check_111111111111000 check_111111111111001

private def box_11111111111101 : RayRectangle := box_1111111111110.half false true

private def pw714 := cornerPower qLo qHi (493113/500000:ℚ) (9782568452034,9782568452038) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (998149/1000000:ℚ) (9970678231082,9970678231085) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (506887/500000:ℚ) (10219190569705,10219190569710) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw0,pw684,![pw714,pw715,pw715,pw716]⟩

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_sharp box_11111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt165 pt158 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw17,pw51] (by decide +kernel) (gx:=gap47Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 false check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def box_111111111111100 : RayRectangle := box_11111111111110.half true false

private def pw717 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (31693643/32000000:ℚ) (9848686589409,9848686589413) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (31056357/32000000:ℚ) (9536660687534,9536660687541) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (32056357/32000000:ℚ) (10027928041113,10027928041116) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (31306357/32000000:ℚ) (9658622819082,9658622819087) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw645,pw717,![pw718,pw719,pw720,pw721]⟩

private def pw722 := cornerPower qLo qHi (63473259/64000000:ℚ) (9869866759795,9869866759799) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (63026741/64000000:ℚ) (9760046343268,9760046343273) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (64026741/64000000:ℚ) (10006623228356,10006623228359) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (63526741/64000000:ℚ) (9883050970233,9883050970237) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw684,pw717,![pw722,pw723,pw724,pw725]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw62.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111100 : CornerCheck form profiles criticalQ box_111111111111100 :=
  cornerCheck_sharp box_111111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt167 pt165 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw50,pw17] (by decide +kernel) (gx:=gap46Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_111111111111101 : RayRectangle := box_11111111111110.half true true

private def pw726 := cornerPower qLo qHi (63914027/64000000:ℚ) (9978717119806,9978717119809) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (63085973/64000000:ℚ) (9774588263583,9774588263588) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (64085973/64000000:ℚ) (10021299610782,10021299610785) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw684,pw0,![pw726,pw727,pw728,pw727]⟩

private def pw729 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw729.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw729 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111101 : CornerCheck form profiles criticalQ box_111111111111101 :=
  cornerCheck_sharp box_111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt161 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw50,pw17] (by decide +kernel) (gx:=gap46Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_split box_11111111111110 true check_111111111111100 check_111111111111101

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def box_1111111111111100 : RayRectangle := box_111111111111110.half false false

private def box_11111111111111000 : RayRectangle := box_1111111111111100.half true false

private def pw730 := cornerPower qLo qHi (253/256:ℚ) (9814899862368,9814899862372) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (506023/512000:ℚ) (9815606973961,9815606973965) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (503977/512000:ℚ) (9752778379961,9752778379966) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (511977/512000:ℚ) (9999288014480,9999288014483) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (509977/512000:ℚ) (9937447818772,9937447818775) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw684,pw730,![pw731,pw732,pw733,pw734]⟩

private def pw735 := cornerPower qLo qHi (25230191/25600000:ℚ) (9772010953589,9772010953594) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (25369809/25600000:ℚ) (9857858052257,9857858052261) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (25569809/25600000:ℚ) (9981314416195,9981314416198) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (25769809/25600000:ℚ) (10105336942602,10105336942606) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw717,pw684,![pw735,pw736,pw737,pw738]⟩

private def pw739 := cornerPower qLo qHi (126591723/128000000:ℚ) (9826181825420,9826181825424) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (126908277/128000000:ℚ) (9865154812095,9865154812098) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (127908277/128000000:ℚ) (9988644762260,9988644762263) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (128408277/128000000:ℚ) (10050602122095,10050602122099) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw717,pw730,![pw739,pw740,pw741,pw742]⟩

private def pw743 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap52Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (253/256:ℚ) pw62.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111000 : CornerCheck form profiles criticalQ box_11111111111111000 :=
  cornerCheck_sharp box_11111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt170 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw17,pw50] (by decide +kernel) (gx:=gap50Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_11111111111111001 : RayRectangle := box_1111111111111100.half true true

private def pw744 := cornerPower qLo qHi (127032491/128000000:ℚ) (9880463141106,9880463141110) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (126967509/128000000:ℚ) (9872453564365,9872453564369) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (127967509/128000000:ℚ) (9995977094278,9995977094281) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw717,pw717,![pw744,pw745,pw746,pw746]⟩

private def pw747 := cornerPower (2-qHi) (2-qLo) (256/253:ℚ) (10049044312208,10049044312213) (by decide +kernel)

private def gap53Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (127/128:ℚ) pw747.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw747 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111001 : CornerCheck form profiles criticalQ box_11111111111111001 :=
  cornerCheck_sharp box_11111111111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt170 pt168 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw50,pw50] (by decide +kernel) (gx:=gap50Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_1111111111111100 : CornerCheck form profiles criticalQ box_1111111111111100 :=
  cornerCheck_split box_1111111111111100 true check_11111111111111000 check_11111111111111001

private def box_1111111111111101 : RayRectangle := box_111111111111110.half false true

private def pw748 := cornerPower qLo qHi (993113/1000000:ℚ) (9891063718257,9891063718261) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (1998149/2000000:ℚ) (9985335143288,9985335143292) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (1006887/1000000:ℚ) (10109376034113,10109376034116) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw0,pw717,![pw748,pw749,pw749,pw750]⟩

private theorem check_1111111111111101 : CornerCheck form profiles criticalQ box_1111111111111101 :=
  cornerCheck_sharp box_1111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt173 pt166 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw17,pw50] (by decide +kernel) (gx:=gap51Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_split box_111111111111110 false check_1111111111111100 check_1111111111111101

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def box_11111111111111100 : RayRectangle := box_1111111111111110.half true false

private def pw751 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (63693643/64000000:ℚ) (9924236861270,9924236861274) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (63056357/64000000:ℚ) (9767316304605,9767316304610) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (64056357/64000000:ℚ) (10013960427250,10013960427253) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (63306357/64000000:ℚ) (9828764398780,9828764398784) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw684,pw751,![pw752,pw753,pw754,pw755]⟩

private def pw756 := cornerPower qLo qHi (127473259/128000000:ℚ) (9934854741441,9934854741445) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (127026741/128000000:ℚ) (9879754308683,9879754308687) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (128026741/128000000:ℚ) (10003311411868,10003311411871) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (127526741/128000000:ℚ) (9941462015947,9941462015950) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw717,pw751,![pw756,pw757,pw758,pw759]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw729.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw729 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111100 : CornerCheck form profiles criticalQ box_11111111111111100 :=
  cornerCheck_sharp box_11111111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt168 pt175 pt173 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw50,pw17] (by decide +kernel) (gx:=gap50Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_11111111111111101 : RayRectangle := box_1111111111111110.half true true

private def pw760 := cornerPower qLo qHi (127914027/128000000:ℚ) (9989356467995,9989356467998) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (127085973/128000000:ℚ) (9887057044664,9887057044667) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (128085973/128000000:ℚ) (10010647714649,10010647714652) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw717,pw0,![pw760,pw761,pw762,pw761]⟩

private def pw763 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap55Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw763.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw763 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111101 : CornerCheck form profiles criticalQ box_11111111111111101 :=
  cornerCheck_sharp box_11111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt175 pt169 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw50,pw17] (by decide +kernel) (gx:=gap50Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_split box_1111111111111110 true check_11111111111111100 check_11111111111111101

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def box_111111111111111100 : RayRectangle := box_11111111111111110.half false false

private def box_1111111111111111000 : RayRectangle := box_111111111111111100.half true false

private def pw764 := cornerPower qLo qHi (509/512:ℚ) (9907290387506,9907290387509) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (1018023/1024000:ℚ) (9907645165613,9907645165616) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (1015977/1024000:ℚ) (9876103687542,9876103687546) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (1023977/1024000:ℚ) (9999644004901,9999644004904) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (1021977/1024000:ℚ) (9968705801597,9968705801600) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw717,pw764,![pw765,pw766,pw767,pw768]⟩

private def pw769 := cornerPower qLo qHi (50830191/51200000:ℚ) (9885762905275,9885762905279) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (50969809/51200000:ℚ) (9928835147567,9928835147571) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (51169809/51200000:ℚ) (9990655595824,9990655595827) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (51369809/51200000:ℚ) (10052617549715,10052617549718) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw751,pw717,![pw769,pw770,pw771,pw772]⟩

private def pw773 := cornerPower qLo qHi (254591723/256000000:ℚ) (9912950305297,9912950305301) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (254908277/256000000:ℚ) (9932492949616,9932492949619) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (255908277/256000000:ℚ) (9994321785936,9994321785939) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (256408277/256000000:ℚ) (10025289277942,10025289277945) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw751,pw764,![pw773,pw774,pw775,pw776]⟩

private def pw777 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap56Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (509/512:ℚ) pw729.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw729 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111000 : CornerCheck form profiles criticalQ box_1111111111111111000 :=
  cornerCheck_sharp box_1111111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt173 pt178 pt179 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw17,pw50] (by decide +kernel) (gx:=gap54Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_1111111111111111001 : RayRectangle := box_111111111111111100.half true true

private def pw778 := cornerPower qLo qHi (255032491/256000000:ℚ) (9940165252779,9940165252783) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (254967509/256000000:ℚ) (9936151248887,9936151248890) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (255967509/256000000:ℚ) (9997988472461,9997988472464) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw751,pw751,![pw778,pw779,pw780,pw780]⟩

private def pw781 := cornerPower (2-qHi) (2-qLo) (512/509:ℚ) (10024419897030,10024419897033) (by decide +kernel)

private def gap57Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (255/256:ℚ) pw781.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw781 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111001 : CornerCheck form profiles criticalQ box_1111111111111111001 :=
  cornerCheck_sharp box_1111111111111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt178 pt176 pt180 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw50,pw50] (by decide +kernel) (gx:=gap54Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private theorem check_111111111111111100 : CornerCheck form profiles criticalQ box_111111111111111100 :=
  cornerCheck_split box_111111111111111100 true check_1111111111111111000 check_1111111111111111001

private def box_111111111111111101 : RayRectangle := box_11111111111111110.half false true

private def pw782 := cornerPower qLo qHi (1993113/2000000:ℚ) (9945476811424,9945476811427) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (3998149/4000000:ℚ) (9992666578771,9992666578774) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (2006887/2000000:ℚ) (10054633126475,10054633126478) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw0,pw751,![pw782,pw783,pw783,pw784]⟩

private theorem check_111111111111111101 : CornerCheck form profiles criticalQ box_111111111111111101 :=
  cornerCheck_sharp box_111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt179 pt181 pt174 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw17,pw50] (by decide +kernel) (gx:=gap55Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_split box_11111111111111110 false check_111111111111111100 check_111111111111111101

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw785 := cornerPower qLo qHi (255914027/256000000:ℚ) (9994677711093,9994677711096) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (255085973/256000000:ℚ) (9943469338901,9943469338905) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (256085973/256000000:ℚ) (10005323334566,10005323334569) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw751,pw0,![pw785,pw786,pw787,pw786]⟩

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt176 pt177 pt181 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw50,pw17] (by decide +kernel) (gx:=gap54Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private theorem check_111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_11111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111 :=
  cornerCheck_split box_11111111111111111 false check_111111111111111110 check_111111111111111111

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_split box_1111111111111111 true check_11111111111111110 check_11111111111111111

private theorem check_111111111111111 : CornerCheck form profiles criticalQ box_111111111111111 :=
  cornerCheck_split box_111111111111111 false check_1111111111111110 check_1111111111111111

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_split box_11111111111111 true check_111111111111110 check_111111111111111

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (17/50:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (9/25:ℚ), (7/50:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (33/100:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (7/20:ℚ), (7/50:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(10592509/50000000:ℚ), (16289027/50000000:ℚ), (180613/390625:ℚ)], ![(10592509/50000000:ℚ), (15289027/50000000:ℚ), (376851/781250:ℚ)], ![(8467509/50000000:ℚ), (18414027/50000000:ℚ), (180613/390625:ℚ)], ![(7467509/50000000:ℚ), (18414027/50000000:ℚ), (376851/781250:ℚ)], ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)], ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)], ![(17/100:ℚ), (9/25:ℚ), (47/100:ℚ)], ![(3/20:ℚ), (9/25:ℚ), (49/100:ℚ)]]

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

end HlawkaHalfThinBandBox011Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (17/50:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (9/25:ℚ), (7/50:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (33/100:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (7/20:ℚ), (7/50:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(10592509/50000000:ℚ), (16289027/50000000:ℚ), (180613/390625:ℚ)], ![(10592509/50000000:ℚ), (15289027/50000000:ℚ), (376851/781250:ℚ)], ![(8467509/50000000:ℚ), (18414027/50000000:ℚ), (180613/390625:ℚ)], ![(7467509/50000000:ℚ), (18414027/50000000:ℚ), (376851/781250:ℚ)], ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)], ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)], ![(17/100:ℚ), (9/25:ℚ), (47/100:ℚ)], ![(3/20:ℚ), (9/25:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaHalfThinBandBox011Chart0.center x y,?_⟩
  intro j
  have H := HlawkaHalfThinBandBox011Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

