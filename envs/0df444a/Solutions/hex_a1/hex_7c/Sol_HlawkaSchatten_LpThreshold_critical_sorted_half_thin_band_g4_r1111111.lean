-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g4_r1111111
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:16:13.422141+00:00
-- url     : https://prove2.me/submissions/0c9d9c35-6590-478b-a787-dd6a1bc2b9fb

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

namespace HlawkaHalfThinBandBox11001Chart0R1111111

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(967199/1000000:ℚ), (258257/1000000:ℚ), (-14091/62500:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)] ![(11029699/100000000:ℚ), (44195757/100000000:ℚ), (2798409/6250000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)] ![(11029699/100000000:ℚ), (42195757/100000000:ℚ), (2923409/6250000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)] ![(9967199/100000000:ℚ), (45258257/100000000:ℚ), (2798409/6250000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)] ![(6967199/100000000:ℚ), (46758257/100000000:ℚ), (2892159/6250000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)] ![(6967199/100000000:ℚ), (46258257/100000000:ℚ), (2923409/6250000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)] ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)] ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)] ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)] ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)]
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

private def diagRadius : ℚ := (1/1024:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_1111111 : RayRectangle := ⟨⟨(7/8:ℚ),(1:ℚ)⟩,⟨(3/4:ℚ),(1:ℚ)⟩⟩

private def box_11111110 : RayRectangle := box_1111111.half true false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw0 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (2561469/3200000:ℚ) (7027423704934,7027423704953) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (2638531/3200000:ℚ) (7365453889505,7365453889523) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (3038531/3200000:ℚ) (9212129764515,9212129764523) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (3438531/3200000:ℚ) (11206944724075,11206944724087) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (13420073/16000000:ℚ) (7567704631012,7567704631030) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (13579927/16000000:ℚ) (7711075108801,7711075108818) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (15579927/16000000:ℚ) (9587082155255,9587082155261) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (16579927/16000000:ℚ) (10580536529317,10580536529324) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (423409/500000:ℚ) (7683338834088,7683338834104) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (451591/500000:ℚ) (8509527913692,8509527913704) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (576591/500000:ℚ) (12534464331942,12534464331964) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw11,pw1,![pw12,pw13,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1770227/2000000:ℚ) (8241292846915,8241292846929) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (1854773/2000000:ℚ) (8873798185745,8873798185755) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (2229773/2000000:ℚ) (11881159324046,11881159324063) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw11,pw6,![pw15,pw16,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw19.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw21.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw22 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw25 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_sharp box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw23,pw24,pw25] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw26 := cornerPower qLo qHi (14032801/16000000:ℚ) (8122613431387,8122613431401) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (13967199/16000000:ℚ) (8062510884221,8062510884236) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (15967199/16000000:ℚ) (9967526766455,9967526766458) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw26,pw27,pw28,pw28]⟩

private def pw29 := cornerPower qLo qHi (923409/1000000:ℚ) (8813551591899,8813551591909) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (951591/1000000:ℚ) (9243673020583,9243673020591) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (1076591/1000000:ℚ) (11240851973928,11240851973940) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw11,pw0,![pw29,pw30,pw30,pw31]⟩

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw32.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_sharp box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw33,pw34,pw35] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def box_1111111100 : RayRectangle := box_111111110.half true false

private def box_11111111000 : RayRectangle := box_1111111100.half false false

private def box_111111110000 : RayRectangle := box_11111111000.half true false

private def box_1111111100000 : RayRectangle := box_111111110000.half false false

private def pw36 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (2867833/3200000:ℚ) (8405468672545,8405468672558) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (2832167/3200000:ℚ) (8240388040651,8240388040664) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3232167/3200000:ℚ) (10159791176225,10159791176229) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (3132167/3200000:ℚ) (9666111823209,9666111823215) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw36,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (113004151/128000000:ℚ) (8207839327267,8207839327280) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (112995849/128000000:ℚ) (8206883615709,8206883615723) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (126995849/128000000:ℚ) (9875946412380,9875946412384) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (128995849/128000000:ℚ) (10123591493464,10123591493468) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw41,pw0,![pw42,pw43,pw44,pw45]⟩

private def pw46 := cornerPower qLo qHi (115455063/128000000:ℚ) (8491774548231,8491774548243) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (114544937/128000000:ℚ) (8385921732122,8385921732135) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (128544937/128000000:ℚ) (10067560902428,10067560902432) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (126544937/128000000:ℚ) (9820426532359,9820426532363) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw41,pw36,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (57/64:ℚ) pw19.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw19.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_1111111100000 : CornerCheck form profiles criticalQ box_1111111100000 :=
  cornerCheck_sharp box_1111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw52,pw53,pw53] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_1111111100001 : RayRectangle := box_111111110000.half false true

private def pw54 := cornerPower qLo qHi (56872947/64000000:ℚ) (8293393088027,8293393088040) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (57127053/64000000:ℚ) (8352199846664,8352199846678) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (63127053/64000000:ℚ) (9784678417525,9784678417529) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (65127053/64000000:ℚ) (10280549260432,10280549260437) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw36,pw0,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (58098403/64000000:ℚ) (8578405381966,8578405381978) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (57901597/64000000:ℚ) (8532393606038,8532393606050) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (63901597/64000000:ℚ) (9975641420002,9975641420006) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw36,pw36,![pw58,pw59,pw60,pw60]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (57/64:ℚ) (29/32:ℚ) pw22.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((57/64:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private theorem check_1111111100001 : CornerCheck form profiles criticalQ box_1111111100001 :=
  cornerCheck_sharp box_1111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw52,pw53,pw62] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_111111110000 : CornerCheck form profiles criticalQ box_111111110000 :=
  cornerCheck_split box_111111110000 false check_1111111100000 check_1111111100001

private def box_111111110001 : RayRectangle := box_11111111000.half true true

private def pw63 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (14645529/16000000:ℚ) (8691881425865,8691881425876) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (14354471/16000000:ℚ) (8419693739483,8419693739496) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (16354471/16000000:ℚ) (10353407905972,10353407905977) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (15354471/16000000:ℚ) (9368126552076,9368126552084) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw63,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (59323859/64000000:ℚ) (8866956264687,8866956264697) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (58676141/64000000:ℚ) (8714002940159,8714002940170) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (64676141/64000000:ℚ) (10167963235608,10167963235612) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (62676141/64000000:ℚ) (9674135057727,9674135057732) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw36,pw63,![pw68,pw69,pw70,pw71]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw52.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110001 : CornerCheck form profiles criticalQ box_111111110001 :=
  cornerCheck_sharp box_111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt11 pt10 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw61,pw62,pw34] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_split box_11111111000 true check_111111110000 check_111111110001

private def box_11111111001 : RayRectangle := box_1111111100.half false true

private def box_111111110010 : RayRectangle := box_11111111001.half true false

private def pw72 := cornerPower qLo qHi (5761469/6400000:ℚ) (8465480656085,8465480656097) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (5838531/6400000:ℚ) (8645645567597,8645645567609) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (6238531/6400000:ℚ) (9603082553186,9603082553191) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (6638531/6400000:ℚ) (10597129600257,10597129600265) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw63,pw0,![pw72,pw73,pw74,pw75]⟩

private def pw76 := cornerPower qLo qHi (29420073/32000000:ℚ) (8752638481085,8752638481096) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (29579927/32000000:ℚ) (8828134988164,8828134988175) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (31579927/32000000:ℚ) (9792737824909,9792737824913) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (32579927/32000000:ℚ) (10288757025798,10288757025803) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw63,pw36,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private theorem check_111111110010 : CornerCheck form profiles criticalQ box_111111110010 :=
  cornerCheck_sharp box_111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw23,pw34,pw80] (by decide +kernel) (gx:=gap6Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_111111110011 : RayRectangle := box_11111111001.half true true

private def box_1111111100110 : RayRectangle := box_111111110011.half false false

private def box_11111111001100 : RayRectangle := box_1111111100110.half true false

private def box_111111110011000 : RayRectangle := box_11111111001100.half false false

private def pw81 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (58711131/64000000:ℚ) (8722240428760,8722240428771) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (58288869/64000000:ℚ) (8623021816304,8623021816316) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (64288869/64000000:ℚ) (10071632902488,10071632902492) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (63288869/64000000:ℚ) (9824461356172,9824461356176) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw36,pw81,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (117/128:ℚ) (8672578755516,8672578755527) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (46627071/51200000:ℚ) (8621842388246,8621842388258) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (46572929/51200000:ℚ) (8605980032472,8605980032484) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (50972929/51200000:ℚ) (9929798458867,9929798458871) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (51372929/51200000:ℚ) (10053585275938,10053585275941) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw86,pw36,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (235586267/256000000:ℚ) (8765944399687,8765944399698) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (234413733/256000000:ℚ) (8696894973271,8696894973282) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (256413733/256000000:ℚ) (10025627390210,10025627390213) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (254413733/256000000:ℚ) (9901968229890,9901968229893) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw86,pw81,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (117/128:ℚ) pw52.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((117/128:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw52.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110011000 : CornerCheck form profiles criticalQ box_111111110011000 :=
  cornerCheck_sharp box_111111110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw61,pw53,pw53] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_111111110011001 : RayRectangle := box_11111111001100.half false true

private def pw96 := cornerPower qLo qHi (116938549/128000000:ℚ) (8665360311186,8665360311197) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (117061451/128000000:ℚ) (8679799417948,8679799417959) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (127061451/128000000:ℚ) (9884033476318,9884033476322) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (129061451/128000000:ℚ) (10131752797136,10131752797140) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw81,pw36,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (23632801/25600000:ℚ) (8809728936820,8809728936830) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (23567199/25600000:ℚ) (8771000449095,8771000449106) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (25567199/25600000:ℚ) (9979699660648,9979699660651) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw81,pw81,![pw100,pw101,pw102,pw102]⟩

private def pw103 := cornerPower (2-qHi) (2-qLo) (128/117:ℚ) (10379978839242,10379978839255) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (117/128:ℚ) (59/64:ℚ) pw103.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((117/128:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(117/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110011001 : CornerCheck form profiles criticalQ box_111111110011001 :=
  cornerCheck_sharp box_111111110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw61,pw53,pw53] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_11111111001100 : CornerCheck form profiles criticalQ box_11111111001100 :=
  cornerCheck_split box_11111111001100 false check_111111110011000 check_111111110011001

private def box_11111111001101 : RayRectangle := box_1111111100110.half true true

private def pw104 := cornerPower qLo qHi (119389461/128000000:ℚ) (8954976052591,8954976052600) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (118610539/128000000:ℚ) (8862552824864,8862552824874) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (128610539/128000000:ℚ) (10075705510249,10075705510252) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (126610539/128000000:ℚ) (9828496791651,9828496791656) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw81,pw63,![pw104,pw105,pw106,pw107]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (59/64:ℚ) (15/16:ℚ) pw61.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111001101 : CornerCheck form profiles criticalQ box_11111111001101 :=
  cornerCheck_sharp box_11111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt12 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw23,pw53,pw34] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1111111100110 : CornerCheck form profiles criticalQ box_1111111100110 :=
  cornerCheck_split box_1111111100110 true check_11111111001100 check_11111111001101

private def box_1111111100111 : RayRectangle := box_111111110011.half false true

private def box_11111111001110 : RayRectangle := box_1111111100111.half true false

private def pw108 := cornerPower qLo qHi (29726437/32000000:ℚ) (8897539289985,8897539289995) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (29773563/32000000:ℚ) (8919906298784,8919906298794) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (31773563/32000000:ℚ) (9888077924369,9888077924373) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32273563/32000000:ℚ) (10135834359135,10135834359139) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw63,pw81,![pw108,pw109,pw110,pw111]⟩

private theorem check_11111111001110 : CornerCheck form profiles criticalQ box_11111111001110 :=
  cornerCheck_sharp box_11111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt14 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw23,pw34,pw62] (by decide +kernel) (gx:=gap10Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_11111111001111 : RayRectangle := box_1111111100111.half true true

private def box_111111110011110 : RayRectangle := box_11111111001111.half false false

private def pw112 := cornerPower qLo qHi (119/128:ℚ) (8908720203670,8908720203680) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (237069753/256000000:ℚ) (8853593935112,8853593935123) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (236930247/256000000:ℚ) (8845337728174,8845337728184) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (254930247/256000000:ℚ) (9933849807380,9933849807383) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (256930247/256000000:ℚ) (10057655189112,10057655189115) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw112,pw81,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (47904133/51200000:ℚ) (8999106174332,8999106174342) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (47695867/51200000:ℚ) (8937174783334,8937174783343) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (51295867/51200000:ℚ) (10029693123123,10029693123126) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (50895867/51200000:ℚ) (9906015384547,9906015384550) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw112,pw63,![pw117,pw118,pw119,pw120]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (59/64:ℚ) (119/128:ℚ) pw61.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((59/64:ℚ):ℝ) ((119/128:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw61 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110011110 : CornerCheck form profiles criticalQ box_111111110011110 :=
  cornerCheck_sharp box_111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw23,pw23,pw53,pw53] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_111111110011111 : RayRectangle := box_11111111001111.half false true

private def pw121 := cornerPower qLo qHi (30032801/32000000:ℚ) (9043316310360,9043316310369) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (29967199/32000000:ℚ) (9012027408591,9012027408600) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (31967199/32000000:ℚ) (9983758510455,9983758510458) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw63,pw63,![pw121,pw122,pw123,pw123]⟩

private def pw124 := cornerPower (2-qHi) (2-qLo) (128/119:ℚ) (10307215014260,10307215014271) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (119/128:ℚ) (15/16:ℚ) pw124.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((119/128:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(119/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110011111 : CornerCheck form profiles criticalQ box_111111110011111 :=
  cornerCheck_sharp box_111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt21 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw23,pw53,pw53] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11111111001111 : CornerCheck form profiles criticalQ box_11111111001111 :=
  cornerCheck_split box_11111111001111 false check_111111110011110 check_111111110011111

private theorem check_1111111100111 : CornerCheck form profiles criticalQ box_1111111100111 :=
  cornerCheck_split box_1111111100111 true check_11111111001110 check_11111111001111

private theorem check_111111110011 : CornerCheck form profiles criticalQ box_111111110011 :=
  cornerCheck_split box_111111110011 false check_1111111100110 check_1111111100111

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_split box_11111111001 true check_111111110010 check_111111110011

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 false check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half true true

private def box_11111111010 : RayRectangle := box_1111111101.half true false

private def pw125 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (14951893/16000000:ℚ) (8981820610658,8981820610668) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (14548107/16000000:ℚ) (8600419950624,8600419950636) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (16548107/16000000:ℚ) (10548370286989,10548370286996) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (15048107/16000000:ℚ) (9073599193246,9073599193255) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw0,pw125,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (30645529/32000000:ℚ) (9337484155203,9337484155210) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (30354471/32000000:ℚ) (9197315274791,9197315274799) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (32354471/32000000:ℚ) (10176137719741,10176137719746) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (31354471/32000000:ℚ) (9682160748812,9682160748817) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw63,pw125,![pw130,pw131,pw132,pw133]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw19.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw23.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw23 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private theorem check_11111111010 : CornerCheck form profiles criticalQ box_11111111010 :=
  cornerCheck_sharp box_11111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt25 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw33,pw80,pw34] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11111111011 : RayRectangle := box_1111111101.half true true

private def pw135 := cornerPower qLo qHi (15258257/16000000:ℚ) (9275256053030,9275256053038) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (14741743/16000000:ℚ) (8782558795827,8782558795838) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (16741743/16000000:ℚ) (10744671761376,10744671761384) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw11,![pw135,pw136,pw137,pw136]⟩

private def pw138 := cornerPower qLo qHi (31258257/32000000:ℚ) (9635112880532,9635112880538) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (30741743/32000000:ℚ) (9383991169580,9383991169587) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (32741743/32000000:ℚ) (10369868679808,10369868679814) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw63,pw11,![pw138,pw139,pw140,pw139]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw134.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111011 : CornerCheck form profiles criticalQ box_11111111011 :=
  cornerCheck_sharp box_11111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt26 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw134,pw80,pw24] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_split box_1111111101 true check_11111111010 check_11111111011

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 true check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw141 := cornerPower qLo qHi (1923409/2000000:ℚ) (9399865692023,9399865692030) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1951591/2000000:ℚ) (9619092796376,9619092796381) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (2076591/2000000:ℚ) (10613732265767,10613732265774) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw11,pw63,![pw141,pw142,pw142,pw143]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw23.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw23 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw144 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt24 pt5 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw24,pw34,pw144] (by decide +kernel) (gx:=gap16Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def box_111111111100 : RayRectangle := box_11111111110.half true false

private def box_1111111111000 : RayRectangle := box_111111111100.half false false

private def box_11111111110000 : RayRectangle := box_1111111111000.half true false

private def box_111111111100000 : RayRectangle := box_11111111110000.half false false

private def pw145 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (6067833/6400000:ℚ) (9189965821294,9189965821303) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (6032167/6400000:ℚ) (9104497377702,9104497377711) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (6432167/6400000:ℚ) (10079778725645,10079778725649) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (6332167/6400000:ℚ) (9832532838733,9832532838737) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw63,pw145,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (241004151/256000000:ℚ) (9087606358057,9087606358065) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (240995849/256000000:ℚ) (9087110197394,9087110197403) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (254995849/256000000:ℚ) (9937901765789,9937901765792) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (256995849/256000000:ℚ) (10061725710207,10061725710211) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw150,pw63,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (243455063/256000000:ℚ) (9234519193830,9234519193838) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (242544937/256000000:ℚ) (9179862843934,9179862843943) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (256544937/256000000:ℚ) (10033759464400,10033759464403) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (254544937/256000000:ℚ) (9910063149549,9910063149552) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw150,pw145,![pw155,pw156,pw157,pw158]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (121/128:ℚ) pw23.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((121/128:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw23 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw23.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw23 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100000 : CornerCheck form profiles criticalQ box_111111111100000 :=
  cornerCheck_sharp box_111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw33,pw53,pw53] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_111111111100001 : RayRectangle := box_11111111110000.half false true

private def pw159 := cornerPower qLo qHi (120872947/128000000:ℚ) (9131976215254,9131976215263) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (121127053/128000000:ℚ) (9162422650225,9162422650234) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (127127053/128000000:ℚ) (9892122983055,9892122983058) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (129127053/128000000:ℚ) (10139916527824,10139916527828) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw145,pw63,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (122098403/128000000:ℚ) (9279152041412,9279152041420) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (121901597/128000000:ℚ) (9255457364265,9255457364272) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (127901597/128000000:ℚ) (9987817969358,9987817969361) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw145,pw145,![pw163,pw164,pw165,pw165]⟩

private def pw166 := cornerPower (2-qHi) (2-qLo) (128/121:ℚ) (10236161389717,10236161389726) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (121/128:ℚ) (61/64:ℚ) pw166.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((121/128:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw166 (B:=(121/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100001 : CornerCheck form profiles criticalQ box_111111111100001 :=
  cornerCheck_sharp box_111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw33,pw53,pw53] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11111111110000 : CornerCheck form profiles criticalQ box_11111111110000 :=
  cornerCheck_split box_11111111110000 false check_111111111100000 check_111111111100001

private def box_11111111110001 : RayRectangle := box_1111111111000.half true true

private def pw167 := cornerPower qLo qHi (123323859/128000000:ℚ) (9427194495992,9427194495999) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (122676141/128000000:ℚ) (9348838511227,9348838511234) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (128676141/128000000:ℚ) (10083852548614,10083852548617) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (126676141/128000000:ℚ) (9836569497350,9836569497354) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw145,pw125,![pw167,pw168,pw169,pw170]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) pw33.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110001 : CornerCheck form profiles criticalQ box_11111111110001 :=
  cornerCheck_sharp box_11111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt26 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw53,pw34] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_split box_1111111111000 true check_11111111110000 check_11111111110001

private def box_1111111111001 : RayRectangle := box_111111111100.half false true

private def box_11111111110010 : RayRectangle := box_1111111111001.half true false

private def pw171 := cornerPower qLo qHi (12161469/12800000:ℚ) (9220954951692,9220954951700) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (12238531/12800000:ℚ) (9313734568240,9313734568248) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (12638531/12800000:ℚ) (9800799681034,9800799681039) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (13038531/12800000:ℚ) (10296967208426,10296967208431) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw125,pw63,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (61420073/64000000:ℚ) (9368655761025,9368655761032) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (61579927/64000000:ℚ) (9407331605285,9407331605292) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (63579927/64000000:ℚ) (9896168652309,9896168652313) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (64579927/64000000:ℚ) (10143999303139,10143999303143) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw125,pw145,![pw175,pw176,pw177,pw178]⟩

private theorem check_11111111110010 : CornerCheck form profiles criticalQ box_11111111110010 :=
  cornerCheck_sharp box_11111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw34,pw62] (by decide +kernel) (gx:=gap20Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11111111110011 : RayRectangle := box_1111111111001.half true true

private def box_111111111100110 : RayRectangle := box_11111111110011.half false false

private def box_1111111111001100 : RayRectangle := box_111111111100110.half true false

private def box_11111111110011000 : RayRectangle := box_1111111111001100.half false false

private def pw179 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (122711131/128000000:ℚ) (9353065165378,9353065165385) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (122288869/128000000:ℚ) (9302104690665,9302104690672) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (128288869/128000000:ℚ) (10035792863155,10035792863158) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (127288869/128000000:ℚ) (9912087260908,9912087260912) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw145,pw179,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower qLo qHi (245/256:ℚ) (9327572083512,9327572083519) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (97827071/102400000:ℚ) (9301498236992,9301498236999) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (97772929/102400000:ℚ) (9293340366021,9293340366028) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (102172929/102400000:ℚ) (9964876413370,9964876413373) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (102572929/102400000:ℚ) (10026779426573,10026779426576) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw184,pw145,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (491586267/512000000:ℚ) (9375476840952,9375476840959) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (490413733/512000000:ℚ) (9340057956542,9340057956549) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (512413733/512000000:ℚ) (10012810669084,10012810669087) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (510413733/512000000:ℚ) (9950939560688,9950939560692) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw184,pw179,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (245/256:ℚ) pw33.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((245/256:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (123/128:ℚ) pw33.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((123/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110011000 : CornerCheck form profiles criticalQ box_11111111110011000 :=
  cornerCheck_sharp box_11111111110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt38 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw53,pw53] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11111111110011001 : RayRectangle := box_1111111111001100.half false true

private def pw194 := cornerPower qLo qHi (244938549/256000000:ℚ) (9323864263761,9323864263768) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (245061451/256000000:ℚ) (9331280447315,9331280447323) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (255061451/256000000:ℚ) (9941954334029,9941954334033) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (257061451/256000000:ℚ) (10065796839160,10065796839164) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw179,pw145,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower qLo qHi (49232801/51200000:ℚ) (9397908306621,9397908306628) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (49167199/51200000:ℚ) (9378068227057,9378068227064) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (51167199/51200000:ℚ) (9989847927200,9989847927204) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw179,pw179,![pw198,pw199,pw200,pw200]⟩

private def pw201 := cornerPower (2-qHi) (2-qLo) (256/245:ℚ) (10183952754103,10183952754111) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (245/256:ℚ) (123/128:ℚ) pw201.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((245/256:ℚ):ℝ) ((123/128:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw201 (B:=(245/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110011001 : CornerCheck form profiles criticalQ box_11111111110011001 :=
  cornerCheck_sharp box_11111111110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw53,pw53] (by decide +kernel) (gx:=gap23Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1111111111001100 : CornerCheck form profiles criticalQ box_1111111111001100 :=
  cornerCheck_split box_1111111111001100 false check_11111111110011000 check_11111111110011001

private def box_1111111111001101 : RayRectangle := box_111111111100110.half true true

private def pw202 := cornerPower qLo qHi (247389461/256000000:ℚ) (9472168285502,9472168285508) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (246610539/256000000:ℚ) (9424942316946,9424942316952) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (256610539/256000000:ℚ) (10037826413977,10037826413981) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (254610539/256000000:ℚ) (9914111524830,9914111524833) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw179,pw125,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (123/128:ℚ) (31/32:ℚ) pw206.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((123/128:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw206 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111001101 : CornerCheck form profiles criticalQ box_1111111111001101 :=
  cornerCheck_sharp box_1111111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt35 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw53,pw34] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_111111111100110 : CornerCheck form profiles criticalQ box_111111111100110 :=
  cornerCheck_split box_111111111100110 true check_1111111111001100 check_1111111111001101

private def box_111111111100111 : RayRectangle := box_11111111110011.half false true

private def box_1111111111001110 : RayRectangle := box_111111111100111.half true false

private def pw207 := cornerPower qLo qHi (61726437/64000000:ℚ) (9442830558746,9442830558753) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (61773563/64000000:ℚ) (9454259539851,9454259539857) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (63773563/64000000:ℚ) (9943980846816,9943980846819) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (64273563/64000000:ℚ) (10067832631563,10067832631566) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw125,pw179,![pw207,pw208,pw209,pw210]⟩

private theorem check_1111111111001110 : CornerCheck form profiles criticalQ box_1111111111001110 :=
  cornerCheck_sharp box_1111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt37 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw34,pw53] (by decide +kernel) (gx:=gap24Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1111111111001111 : RayRectangle := box_111111111100111.half true true

private def box_11111111110011110 : RayRectangle := box_1111111111001111.half false false

private def pw211 := cornerPower qLo qHi (247/256:ℚ) (9448544411521,9448544411527) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (493069753/512000000:ℚ) (9420359550003,9420359550010) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (492930247/512000000:ℚ) (9416135441617,9416135441624) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (510930247/512000000:ℚ) (9966904649204,9966904649207) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (512930247/512000000:ℚ) (10028812303180,10028812303184) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw211,pw179,![pw212,pw213,pw214,pw215]⟩

private def pw216 := cornerPower qLo qHi (99104133/102400000:ℚ) (9494684791894,9494684791900) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (98895867/102400000:ℚ) (9463079554590,9463079554596) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (102495867/102400000:ℚ) (10014842500058,10014842500061) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (102095867/102400000:ℚ) (9952966749190,9952966749194) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw211,pw125,![pw216,pw217,pw218,pw219]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (123/128:ℚ) (247/256:ℚ) pw206.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((123/128:ℚ):ℝ) ((247/256:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw206 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110011110 : CornerCheck form profiles criticalQ box_11111111110011110 :=
  cornerCheck_sharp box_11111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw134,pw53,pw53] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11111111110011111 : RayRectangle := box_1111111111001111.half false true

private def pw220 := cornerPower qLo qHi (62032801/64000000:ℚ) (9517221023013,9517221023019) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (61967199/64000000:ℚ) (9501273601878,9501273601884) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (63967199/64000000:ℚ) (9991878037293,9991878037296) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw125,pw125,![pw220,pw221,pw222,pw222]⟩

private def pw223 := cornerPower (2-qHi) (2-qLo) (256/247:ℚ) (10149646880844,10149646880851) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (247/256:ℚ) (31/32:ℚ) pw223.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((247/256:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw223 (B:=(247/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110011111 : CornerCheck form profiles criticalQ box_11111111110011111 :=
  cornerCheck_sharp box_11111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt44 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw134,pw53,pw53] (by decide +kernel) (gx:=gap26Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1111111111001111 : CornerCheck form profiles criticalQ box_1111111111001111 :=
  cornerCheck_split box_1111111111001111 false check_11111111110011110 check_11111111110011111

private theorem check_111111111100111 : CornerCheck form profiles criticalQ box_111111111100111 :=
  cornerCheck_split box_111111111100111 true check_1111111111001110 check_1111111111001111

private theorem check_11111111110011 : CornerCheck form profiles criticalQ box_11111111110011 :=
  cornerCheck_split box_11111111110011 false check_111111111100110 check_111111111100111

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_split box_1111111111001 true check_11111111110010 check_11111111110011

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 false check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half true true

private def pw224 := cornerPower qLo qHi (63258257/64000000:ℚ) (9816930737403,9816930737407) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (62741743/64000000:ℚ) (9690188895933,9690188895938) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (64741743/64000000:ℚ) (10184314628114,10184314628119) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw125,pw11,![pw224,pw225,pw226,pw225]⟩

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_sharp box_111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw24,pw62,pw34] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 true check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def pw227 := cornerPower qLo qHi (3923409/4000000:ℚ) (9698219498555,9698219498560) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (3951591/4000000:ℚ) (9808863985375,9808863985379) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (4076591/4000000:ℚ) (10305179807813,10305179807818) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw11,pw125,![pw227,pw228,pw228,pw229]⟩

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt47 pt29 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw34,pw34,pw80] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private def box_1111111111110 : RayRectangle := box_111111111111.half false false

private def box_11111111111100 : RayRectangle := box_1111111111110.half true false

private def box_111111111111000 : RayRectangle := box_11111111111100.half false false

private def box_1111111111110000 : RayRectangle := box_111111111111000.half true false

private def box_11111111111100000 : RayRectangle := box_1111111111110000.half false false

private def pw230 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (12467833/12800000:ℚ) (9591826711117,9591826711123) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (12432167/12800000:ℚ) (9548373679564,9548373679570) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (12832167/12800000:ℚ) (10039860116859,10039860116862) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (12732167/12800000:ℚ) (9916135941305,9916135941308) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw125,pw230,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (249/256:ℚ) (9570091093206,9570091093212) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (497004151/512000000:ℚ) (9539776966617,9539776966623) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (496995849/512000000:ℚ) (9539524398920,9539524398926) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (510995849/512000000:ℚ) (9968933037379,9968933037382) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (512995849/512000000:ℚ) (10030845331883,10030845331886) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw235,pw125,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (499455063/512000000:ℚ) (9614447703177,9614447703183) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (498544937/512000000:ℚ) (9586694261449,9586694261455) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (512544937/512000000:ℚ) (10016874483182,10016874483185) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (510544937/512000000:ℚ) (9954994090090,9954994090093) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw235,pw230,![pw240,pw241,pw242,pw243]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (249/256:ℚ) pw134.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((249/256:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (125/128:ℚ) pw134.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100000 : CornerCheck form profiles criticalQ box_11111111111100000 :=
  cornerCheck_sharp box_11111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw24,pw53,pw53] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11111111111100001 : RayRectangle := box_1111111111110000.half false true

private def pw244 := cornerPower qLo qHi (248872947/256000000:ℚ) (9562352610490,9562352610496) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (249127053/256000000:ℚ) (9577831886041,9577831886047) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (255127053/256000000:ℚ) (9946007512036,9946007512039) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (257127053/256000000:ℚ) (10069868575906,10069868575909) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw230,pw125,![pw244,pw245,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (250098403/256000000:ℚ) (9637088355327,9637088355332) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (249901597/256000000:ℚ) (9625071460238,9625071460243) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (255901597/256000000:ℚ) (9993908299627,9993908299630) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw230,pw230,![pw248,pw249,pw250,pw250]⟩

private def pw251 := cornerPower (2-qHi) (2-qLo) (256/249:ℚ) (10115731841170,10115731841176) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (249/256:ℚ) (125/128:ℚ) pw251.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((249/256:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw251 (B:=(249/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100001 : CornerCheck form profiles criticalQ box_11111111111100001 :=
  cornerCheck_sharp box_11111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw24,pw53,pw53] (by decide +kernel) (gx:=gap29Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_1111111111110000 : CornerCheck form profiles criticalQ box_1111111111110000 :=
  cornerCheck_split box_1111111111110000 false check_11111111111100000 check_11111111111100001

private def box_1111111111110001 : RayRectangle := box_111111111111000.half true true

private def pw252 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (62645529/64000000:ℚ) (9666647183434,9666647183439) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (62354471/64000000:ℚ) (9595559661601,9595559661607) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (64354471/64000000:ℚ) (10087926979090,10087926979093) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (63354471/64000000:ℚ) (9840606767437,9840606767441) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw125,pw252,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (251323859/256000000:ℚ) (9712038619763,9712038619768) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (250676141/256000000:ℚ) (9672396759004,9672396759009) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (256676141/256000000:ℚ) (10041893971791,10041893971794) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (254676141/256000000:ℚ) (9918160510325,9918160510329) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw230,pw252,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (63/64:ℚ) pw261.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw261 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110001 : CornerCheck form profiles criticalQ box_1111111111110001 :=
  cornerCheck_sharp box_1111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt55 pt54 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw24,pw53,pw34] (by decide +kernel) (gx:=gap28Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_111111111111000 : CornerCheck form profiles criticalQ box_111111111111000 :=
  cornerCheck_split box_111111111111000 true check_1111111111110000 check_1111111111110001

private def box_111111111111001 : RayRectangle := box_11111111111100.half false true

private def box_1111111111110010 : RayRectangle := box_111111111111001.half true false

private def pw262 := cornerPower qLo qHi (24961469/25600000:ℚ) (9607562950311,9607562950317) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (25038531/25600000:ℚ) (9654616692888,9654616692893) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (25438531/25600000:ℚ) (9900214932067,9900214932071) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (25838531/25600000:ℚ) (10148082685017,10148082685021) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw252,pw125,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (125420073/128000000:ℚ) (9682428591497,9682428591502) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (125579927/128000000:ℚ) (9701995471938,9701995471943) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (127579927/128000000:ℚ) (9948034329681,9948034329684) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (128579927/128000000:ℚ) (10071904672180,10071904672184) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw252,pw230,![pw266,pw267,pw268,pw269]⟩

private theorem check_1111111111110010 : CornerCheck form profiles criticalQ box_1111111111110010 :=
  cornerCheck_sharp box_1111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw24,pw34,pw53] (by decide +kernel) (gx:=gap30Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1111111111110011 : RayRectangle := box_111111111111001.half true true

private def box_11111111111100110 : RayRectangle := box_1111111111110011.half false false

private def box_111111111111001100 : RayRectangle := box_11111111111100110.half true false

private def box_1111111111110011000 : RayRectangle := box_111111111111001100.half false false

private def pw270 := cornerPower qLo qHi (251/256:ℚ) (9692210209335,9692210209340) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (250711131/256000000:ℚ) (9674536699838,9674536699843) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (250288869/256000000:ℚ) (9648723400938,9648723400943) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (256288869/256000000:ℚ) (10017890531798,10017890531801) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (255288869/256000000:ℚ) (9956007817686,9956007817689) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw230,pw270,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (501/512:ℚ) (9661626868712,9661626868718) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (200227071/204800000:ℚ) (9648416050151,9648416050156) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (200172929/204800000:ℚ) (9644281272463,9644281272468) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (204572929/204800000:ℚ) (9982432505298,9982432505301) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (204972929/204800000:ℚ) (10013386409281,10013386409284) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw275,pw230,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower qLo qHi (1003586267/1024000000:ℚ) (9685880614439,9685880614444) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (1002413733/1024000000:ℚ) (9667950610609,9667950610614) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1024413733/1024000000:ℚ) (10006404577909,10006404577912) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (1022413733/1024000000:ℚ) (9975458648959,9975458648962) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw275,pw270,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (501/512:ℚ) pw261.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((501/512:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw261 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (251/256:ℚ) pw261.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((251/256:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw261 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110011000 : CornerCheck form profiles criticalQ box_1111111111110011000 :=
  cornerCheck_sharp box_1111111111110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw24,pw53,pw53] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111111111110011001 : RayRectangle := box_111111111111001100.half false true

private def pw285 := cornerPower qLo qHi (500938549/512000000:ℚ) (9659748655460,9659748655465) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (501061451/512000000:ℚ) (9663505216731,9663505216736) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (511061451/512000000:ℚ) (9970961577887,9970961577890) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (513061451/512000000:ℚ) (10032878512672,10032878512675) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw270,pw230,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (100432801/102400000:ℚ) (9697229434545,9697229434550) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (100367199/102400000:ℚ) (9687191943254,9687191943259) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (102367199/102400000:ℚ) (9994923487882,9994923487885) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw270,pw270,![pw289,pw290,pw291,pw291]⟩

private def pw292 := cornerPower (2-qHi) (2-qLo) (512/501:ℚ) (10090547503284,10090547503289) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (501/512:ℚ) (251/256:ℚ) pw292.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((501/512:ℚ):ℝ) ((251/256:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw292 (B:=(501/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110011001 : CornerCheck form profiles criticalQ box_1111111111110011001 :=
  cornerCheck_sharp box_1111111111110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw24,pw53,pw53] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_111111111111001100 : CornerCheck form profiles criticalQ box_111111111111001100 :=
  cornerCheck_split box_111111111111001100 false check_1111111111110011000 check_1111111111110011001

private def box_111111111111001101 : RayRectangle := box_11111111111100110.half true true

private def pw293 := cornerPower qLo qHi (503389461/512000000:ℚ) (9734763756186,9734763756190) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (502610539/512000000:ℚ) (9710900064839,9710900064844) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (512610539/512000000:ℚ) (10018906618449,10018906618452) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (510610539/512000000:ℚ) (9957021583379,9957021583382) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw270,pw252,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower (2-qHi) (2-qLo) (256/251:ℚ) (10082200096491,10082200096496) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (251/256:ℚ) (63/64:ℚ) pw297.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((251/256:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111001101 : CornerCheck form profiles criticalQ box_111111111111001101 :=
  cornerCheck_sharp box_111111111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt56 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw24,pw53,pw34] (by decide +kernel) (gx:=gap32Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_11111111111100110 : CornerCheck form profiles criticalQ box_11111111111100110 :=
  cornerCheck_split box_11111111111100110 true check_111111111111001100 check_111111111111001101

private def box_11111111111100111 : RayRectangle := box_1111111111110011.half false true

private def box_111111111111001110 : RayRectangle := box_11111111111100111.half true false

private def pw298 := cornerPower qLo qHi (125726437/128000000:ℚ) (9719941785254,9719941785258) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (125773563/128000000:ℚ) (9725716948076,9725716948081) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (127773563/128000000:ℚ) (9971975905264,9971975905267) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (128273563/128000000:ℚ) (10033895160096,10033895160100) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw252,pw270,![pw298,pw299,pw300,pw301]⟩

private theorem check_111111111111001110 : CornerCheck form profiles criticalQ box_111111111111001110 :=
  cornerCheck_sharp box_111111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt58 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw24,pw34,pw53] (by decide +kernel) (gx:=gap34Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111111111111001111 : RayRectangle := box_11111111111100111.half true true

private def box_1111111111110011110 : RayRectangle := box_111111111111001111.half false false

private def pw302 := cornerPower qLo qHi (503/512:ℚ) (9722829208411,9722829208416) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (1005069753/1024000000:ℚ) (9708583158650,9708583158655) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (1004930247/1024000000:ℚ) (9706447391523,9706447391528) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (1022930247/1024000000:ℚ) (9983447263179,9983447263182) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (1024930247/1024000000:ℚ) (10014402327307,10014402327310) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw302,pw270,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower qLo qHi (201504133/204800000:ℚ) (9746133673709,9746133673714) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (201295867/204800000:ℚ) (9730172881311,9730172881316) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (204895867/204800000:ℚ) (10007420234455,10007420234459) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (204495867/204800000:ℚ) (9976473145148,9976473145151) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw302,pw252,![pw307,pw308,pw309,pw310]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (251/256:ℚ) (503/512:ℚ) pw297.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((251/256:ℚ):ℝ) ((503/512:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110011110 : CornerCheck form profiles criticalQ box_1111111111110011110 :=
  cornerCheck_sharp box_1111111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt64 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw24,pw24,pw53,pw53] (by decide +kernel) (gx:=gap35Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1111111111110011111 : RayRectangle := box_111111111111001111.half false true

private def pw311 := cornerPower qLo qHi (126032801/128000000:ℚ) (9757508488776,9757508488781) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (125967199/128000000:ℚ) (9749459797052,9749459797056) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (127967199/128000000:ℚ) (9995938714195,9995938714198) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw252,pw252,![pw311,pw312,pw313,pw313]⟩

private def pw314 := cornerPower (2-qHi) (2-qLo) (512/503:ℚ) (10073876186261,10073876186266) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (503/512:ℚ) (63/64:ℚ) pw314.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((503/512:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw314 (B:=(503/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110011111 : CornerCheck form profiles criticalQ box_1111111111110011111 :=
  cornerCheck_sharp box_1111111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw24,pw53,pw53] (by decide +kernel) (gx:=gap36Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_111111111111001111 : CornerCheck form profiles criticalQ box_111111111111001111 :=
  cornerCheck_split box_111111111111001111 false check_1111111111110011110 check_1111111111110011111

private theorem check_11111111111100111 : CornerCheck form profiles criticalQ box_11111111111100111 :=
  cornerCheck_split box_11111111111100111 true check_111111111111001110 check_111111111111001111

private theorem check_1111111111110011 : CornerCheck form profiles criticalQ box_1111111111110011 :=
  cornerCheck_split box_1111111111110011 false check_11111111111100110 check_11111111111100111

private theorem check_111111111111001 : CornerCheck form profiles criticalQ box_111111111111001 :=
  cornerCheck_split box_111111111111001 true check_1111111111110010 check_1111111111110011

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_split box_11111111111100 false check_111111111111000 check_111111111111001

private def box_11111111111101 : RayRectangle := box_1111111111110.half true true

private def pw315 := cornerPower qLo qHi (127258257/128000000:ℚ) (9908309322833,9908309322837) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (126741743/128000000:ℚ) (9844644648929,9844644648933) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (128741743/128000000:ℚ) (10092002017009,10092002017012) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw252,pw11,![pw315,pw316,pw317,pw316]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw134.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw24.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw24 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_sharp box_11111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt48 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 true check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half false true

private def box_11111111111110 : RayRectangle := box_1111111111111.half true false

private def pw318 := cornerPower qLo qHi (7923409/8000000:ℚ) (9848683141759,9848683141763) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (7951591/8000000:ℚ) (9904261822264,9904261822267) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (8076591/8000000:ℚ) (10152166673392,10152166673396) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw11,pw252,![pw318,pw319,pw319,pw320]⟩

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt68 pt49 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw62] (by decide +kernel) (gx:=gap38Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half true true

private def box_111111111111110 : RayRectangle := box_11111111111111.half false false

private def box_1111111111111100 : RayRectangle := box_111111111111110.half true false

private def box_11111111111111000 : RayRectangle := box_1111111111111100.half false false

private def box_111111111111110000 : RayRectangle := box_11111111111111000.half true false

private def box_1111111111111100000 : RayRectangle := box_111111111111110000.half false false

private def pw321 := cornerPower qLo qHi (253/256:ℚ) (9814899862368,9814899862372) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (25267833/25600000:ℚ) (9795128648042,9795128648046) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (25232167/25600000:ℚ) (9773224005222,9773224005227) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (25632167/25600000:ℚ) (10019922743133,10019922743136) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (25532167/25600000:ℚ) (9958035387166,9958035387170) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw252,pw321,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower qLo qHi (505/512:ℚ) (9784174064243,9784174064248) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (1009004151/1024000000:ℚ) (9768888199893,9768888199897) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (1008995849/1024000000:ℚ) (9768760804752,9768760804757) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (1022995849/1024000000:ℚ) (9984462059128,9984462059132) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (1024995849/1024000000:ℚ) (10015418283370,10015418283373) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw326,pw252,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower qLo qHi (1011455063/1024000000:ℚ) (9806524526361,9806524526366) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (1010544937/1024000000:ℚ) (9792542352050,9792542352055) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (1024544937/1024000000:ℚ) (10008435929047,10008435929050) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (1022544937/1024000000:ℚ) (9977487679413,9977487679416) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw326,pw321,![pw331,pw332,pw333,pw334]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (505/512:ℚ) pw24.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((505/512:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw24 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (253/256:ℚ) pw24.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw24 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100000 : CornerCheck form profiles criticalQ box_1111111111111100000 :=
  cornerCheck_sharp box_1111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1111111111111100001 : RayRectangle := box_111111111111110000.half false true

private def pw335 := cornerPower qLo qHi (504872947/512000000:ℚ) (9780272805563,9780272805568) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (505127053/512000000:ℚ) (9788075897116,9788075897121) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (511127053/512000000:ℚ) (9972990270721,9972990270724) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (513127053/512000000:ℚ) (10034911845540,10034911845543) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw321,pw252,![pw335,pw336,pw337,pw338]⟩

private def pw339 := cornerPower qLo qHi (506098403/512000000:ℚ) (9817925294309,9817925294314) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (505901597/512000000:ℚ) (9811874774577,9811874774581) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (511901597/512000000:ℚ) (9996953978564,9996953978567) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw321,pw321,![pw339,pw340,pw341,pw341]⟩

private def pw342 := cornerPower (2-qHi) (2-qLo) (512/505:ℚ) (10057298405635,10057298405639) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (505/512:ℚ) (253/256:ℚ) pw342.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((505/512:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw342 (B:=(505/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100001 : CornerCheck form profiles criticalQ box_1111111111111100001 :=
  cornerCheck_sharp box_1111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap41Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_111111111111110000 : CornerCheck form profiles criticalQ box_111111111111110000 :=
  cornerCheck_split box_111111111111110000 false check_1111111111111100000 check_1111111111111100001

private def box_111111111111110001 : RayRectangle := box_11111111111111000.half true true

private def pw343 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (126645529/128000000:ℚ) (9832802209212,9832802209216) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (126354471/128000000:ℚ) (9797009558975,9797009558980) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (128354471/128000000:ℚ) (10043927978766,10043927978769) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (127354471/128000000:ℚ) (9920185231882,9920185231886) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw252,pw343,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (507323859/512000000:ℚ) (9855631152462,9855631152466) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (506676141/512000000:ℚ) (9835694975570,9835694975574) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (512676141/512000000:ℚ) (10020938905849,10020938905852) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (510676141/512000000:ℚ) (9959049229049,9959049229052) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw321,pw343,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower (2-qHi) (2-qLo) (256/253:ℚ) (10049044312208,10049044312213) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (127/128:ℚ) pw352.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw352 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110001 : CornerCheck form profiles criticalQ box_111111111111110001 :=
  cornerCheck_sharp box_111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt76 pt75 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap40Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_11111111111111000 : CornerCheck form profiles criticalQ box_11111111111111000 :=
  cornerCheck_split box_11111111111111000 true check_111111111111110000 check_111111111111110001

private def box_11111111111111001 : RayRectangle := box_1111111111111100.half false true

private def box_111111111111110010 : RayRectangle := box_11111111111111001.half true false

private def pw353 := cornerPower qLo qHi (50561469/51200000:ℚ) (9803056694600,9803056694604) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (50638531/51200000:ℚ) (9826748306715,9826748306719) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (51038531/51200000:ℚ) (9950061299743,9950061299747) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (51438531/51200000:ℚ) (10073940920379,10073940920383) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw343,pw252,![pw353,pw354,pw355,pw356]⟩

private def pw357 := cornerPower qLo qHi (253420073/256000000:ℚ) (9840741493143,9840741493147) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (253579927/256000000:ℚ) (9850581817669,9850581817673) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (255579927/256000000:ℚ) (9974004674257,9974004674260) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (256579927/256000000:ℚ) (10035928569000,10035928569003) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw343,pw321,![pw357,pw358,pw359,pw360]⟩

private theorem check_111111111111110010 : CornerCheck form profiles criticalQ box_111111111111110010 :=
  cornerCheck_sharp box_111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt75 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap42Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111111111111110011 : RayRectangle := box_11111111111111001.half true true

private def box_1111111111111100110 : RayRectangle := box_111111111111110011.half false false

private def box_11111111111111001100 : RayRectangle := box_1111111111111100110.half true false

private def box_111111111111110011000 : RayRectangle := box_11111111111111001100.half false false

private def pw361 := cornerPower qLo qHi (507/512:ℚ) (9845661201681,9845661201685) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (506711131/512000000:ℚ) (9836771555561,9836771555565) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (506288869/512000000:ℚ) (9823782210479,9823782210483) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (512288869/512000000:ℚ) (10008943790609,10008943790612) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (511288869/512000000:ℚ) (9977994960824,9977994960827) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw321,pw361,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower qLo qHi (1013/1024:ℚ) (9830276091197,9830276091201) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (405027071/409600000:ℚ) (9823627511429,9823627511433) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (404972929/409600000:ℚ) (9821546261956,9821546261960) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (409372929/409600000:ℚ) (9991214827630,9991214827633) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (409772929/409600000:ℚ) (10006692378494,10006692378497) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw366,pw321,![pw367,pw368,pw369,pw370]⟩

private def pw371 := cornerPower qLo qHi (2027586267/2048000000:ℚ) (9842477809282,9842477809287) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (2026413733/2048000000:ℚ) (9833458026656,9833458026660) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (2048413733/2048000000:ℚ) (10003202099780,10003202099783) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (2046413733/2048000000:ℚ) (9987726542528,9987726542532) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw366,pw361,![pw371,pw372,pw373,pw374]⟩

private def pw375 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (1013/1024:ℚ) pw352.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((1013/1024:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw352 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (507/512:ℚ) pw352.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((507/512:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw352 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110011000 : CornerCheck form profiles criticalQ box_111111111111110011000 :=
  cornerCheck_sharp box_111111111111110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt80 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111111111111110011001 : RayRectangle := box_11111111111111001100.half false true

private def pw376 := cornerPower qLo qHi (1012938549/1024000000:ℚ) (9829330950399,9829330950403) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (1013061451/1024000000:ℚ) (9831221265535,9831221265539) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (1023061451/1024000000:ℚ) (9985476893146,9985476893149) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (1025061451/1024000000:ℚ) (10016434277471,10016434277474) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw361,pw321,![pw376,pw377,pw378,pw379]⟩

private def pw380 := cornerPower qLo qHi (202832801/204800000:ℚ) (9848185284241,9848185284245) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (202767199/204800000:ℚ) (9843137357918,9843137357922) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (204767199/204800000:ℚ) (9997461625019,9997461625022) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw361,pw361,![pw380,pw381,pw382,pw382]⟩

private def pw383 := cornerPower (2-qHi) (2-qLo) (1024/1013:ℚ) (10044925916300,10044925916304) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (1013/1024:ℚ) (507/512:ℚ) pw383.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1013/1024:ℚ):ℝ) ((507/512:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw383 (B:=(1013/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110011001 : CornerCheck form profiles criticalQ box_111111111111110011001 :=
  cornerCheck_sharp box_111111111111110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt82 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap45Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_11111111111111001100 : CornerCheck form profiles criticalQ box_11111111111111001100 :=
  cornerCheck_split box_11111111111111001100 false check_111111111111110011000 check_111111111111110011001

private def box_11111111111111001101 : RayRectangle := box_1111111111111100110.half true true

private def pw384 := cornerPower qLo qHi (1015389461/1024000000:ℚ) (9867052949684,9867052949688) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (1014610539/1024000000:ℚ) (9855058776746,9855058776750) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1024610539/1024000000:ℚ) (10009451661682,10009451661685) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (1022610539/1024000000:ℚ) (9978502251753,9978502251756) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw361,pw343,![pw384,pw385,pw386,pw387]⟩

private def pw388 := cornerPower (2-qHi) (2-qLo) (512/507:ℚ) (10040813269273,10040813269277) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (507/512:ℚ) (127/128:ℚ) pw388.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((507/512:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw388 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111001101 : CornerCheck form profiles criticalQ box_11111111111111001101 :=
  cornerCheck_sharp box_11111111111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt77 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap44Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private theorem check_1111111111111100110 : CornerCheck form profiles criticalQ box_1111111111111100110 :=
  cornerCheck_split box_1111111111111100110 true check_11111111111111001100 check_11111111111111001101

private def box_1111111111111100111 : RayRectangle := box_111111111111110011.half false true

private def box_11111111111111001110 : RayRectangle := box_1111111111111100111.half true false

private def pw389 := cornerPower qLo qHi (253726437/256000000:ℚ) (9859603897125,9859603897128) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (253773563/256000000:ℚ) (9862506562075,9862506562079) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (255773563/256000000:ℚ) (9985984324430,9985984324433) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (256273563/256000000:ℚ) (10016942288785,10016942288788) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw343,pw361,![pw389,pw390,pw391,pw392]⟩

private theorem check_11111111111111001110 : CornerCheck form profiles criticalQ box_11111111111111001110 :=
  cornerCheck_sharp box_11111111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt79 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap46Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11111111111111001111 : RayRectangle := box_1111111111111100111.half true true

private def box_111111111111110011110 : RayRectangle := box_11111111111111001111.half false false

private def pw393 := cornerPower qLo qHi (1015/1024:ℚ) (9861055190182,9861055190186) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (2029069753/2048000000:ℚ) (9853893980250,9853893980254) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (2028930247/2048000000:ℚ) (9852820203359,9852820203363) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (2046930247/2048000000:ℚ) (9991722366508,9991722366511) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (2048930247/2048000000:ℚ) (10007200207402,10007200207405) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw393,pw361,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower qLo qHi (406304133/409600000:ℚ) (9872765679046,9872765679050) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (406095867/409600000:ℚ) (9864745947384,9864745947387) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (409695867/409600000:ℚ) (10003709863309,10003709863312) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (409295867/409600000:ℚ) (9988234016001,9988234016004) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw393,pw343,![pw398,pw399,pw400,pw401]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (507/512:ℚ) (1015/1024:ℚ) pw388.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((507/512:ℚ):ℝ) ((1015/1024:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw388 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110011110 : CornerCheck form profiles criticalQ box_111111111111110011110 :=
  cornerCheck_sharp box_111111111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt85 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap47Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111111111110011111 : RayRectangle := box_11111111111111001111.half false true

private def pw402 := cornerPower qLo qHi (254032801/256000000:ℚ) (9878479628663,9878479628667) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (253967199/256000000:ℚ) (9874436630183,9874436630187) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (255967199/256000000:ℚ) (9997969280988,9997969280991) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw343,pw343,![pw402,pw403,pw404,pw404]⟩

private def pw405 := cornerPower (2-qHi) (2-qLo) (1024/1015:ℚ) (10036706357447,10036706357451) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (1015/1024:ℚ) (127/128:ℚ) pw405.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1015/1024:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw405 (B:=(1015/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110011111 : CornerCheck form profiles criticalQ box_111111111111110011111 :=
  cornerCheck_sharp box_111111111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt88 pt86 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap48Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private theorem check_11111111111111001111 : CornerCheck form profiles criticalQ box_11111111111111001111 :=
  cornerCheck_split box_11111111111111001111 false check_111111111111110011110 check_111111111111110011111

private theorem check_1111111111111100111 : CornerCheck form profiles criticalQ box_1111111111111100111 :=
  cornerCheck_split box_1111111111111100111 true check_11111111111111001110 check_11111111111111001111

private theorem check_111111111111110011 : CornerCheck form profiles criticalQ box_111111111111110011 :=
  cornerCheck_split box_111111111111110011 false check_1111111111111100110 check_1111111111111100111

private theorem check_11111111111111001 : CornerCheck form profiles criticalQ box_11111111111111001 :=
  cornerCheck_split box_11111111111111001 true check_111111111111110010 check_111111111111110011

private theorem check_1111111111111100 : CornerCheck form profiles criticalQ box_1111111111111100 :=
  cornerCheck_split box_1111111111111100 false check_11111111111111000 check_11111111111111001

private def box_1111111111111101 : RayRectangle := box_111111111111110.half true true

private def pw406 := cornerPower qLo qHi (255258257/256000000:ℚ) (9954115697087,9954115697090) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (254741743/256000000:ℚ) (9922210105969,9922210105973) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (256741743/256000000:ℚ) (10045962137775,10045962137778) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw343,pw11,![pw406,pw407,pw408,pw407]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw24.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw24 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw409 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap50Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw409.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw409 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111101 : CornerCheck form profiles criticalQ box_1111111111111101 :=
  cornerCheck_sharp box_1111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt69 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_split box_111111111111110 true check_1111111111111100 check_1111111111111101

private def box_111111111111111 : RayRectangle := box_11111111111111.half false true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half true false

private def pw410 := cornerPower qLo qHi (15923409/16000000:ℚ) (9924235132577,9924235132580) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (15951591/16000000:ℚ) (9952088422215,9952088422218) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (16076591/16000000:ℚ) (10075977320494,10075977320497) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw11,pw343,![pw410,pw411,pw411,pw412]⟩

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt89 pt70 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap50Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half true true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half false false

private def box_111111111111111100 : RayRectangle := box_11111111111111110.half true false

private def box_1111111111111111000 : RayRectangle := box_111111111111111100.half false false

private def box_11111111111111110000 : RayRectangle := box_1111111111111111000.half true false

private def box_111111111111111100000 : RayRectangle := box_11111111111111110000.half false false

private def pw413 := cornerPower qLo qHi (509/512:ℚ) (9907290387506,9907290387509) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (50867833/51200000:ℚ) (9897368681084,9897368681088) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (50832167/51200000:ℚ) (9886372020309,9886372020313) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (51232167/51200000:ℚ) (10009959542265,10009959542268) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (51132167/51200000:ℚ) (9979009552200,9979009552203) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw343,pw413,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (1017/1024:ℚ) (9891869786718,9891869786722) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (2033004151/2048000000:ℚ) (9884194798348,9884194798352) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (2032995849/2048000000:ℚ) (9884130824241,9884130824245) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (2046995849/2048000000:ℚ) (9992229914901,9992229914904) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (2048995849/2048000000:ℚ) (10007708045821,10007708045824) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw418,pw343,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (2035455063/2048000000:ℚ) (9903087880883,9903087880886) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (2034544937/2048000000:ℚ) (9896070535972,9896070535976) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (2048544937/2048000000:ℚ) (10004217636350,10004217636353) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (2046544937/2048000000:ℚ) (9988741498989,9988741498992) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw418,pw413,![pw423,pw424,pw425,pw426]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1017/1024:ℚ) pw409.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1017/1024:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw409 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (509/512:ℚ) pw409.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw409 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100000 : CornerCheck form profiles criticalQ box_111111111111111100000 :=
  cornerCheck_sharp box_111111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_111111111111111100001 : RayRectangle := box_11111111111111110000.half false true

private def pw427 := cornerPower qLo qHi (1016872947/1024000000:ℚ) (9889911187918,9889911187922) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (1017127053/1024000000:ℚ) (9893828528656,9893828528660) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (1023127053/1024000000:ℚ) (9986491765230,9986491765233) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (1025127053/1024000000:ℚ) (10017450309608,10017450309611) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw413,pw343,![pw427,pw428,pw429,pw430]⟩

private def pw431 := cornerPower qLo qHi (1018098403/1024000000:ℚ) (9908808299956,9908808299960) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (1017901597/1024000000:ℚ) (9905772560883,9905772560886) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (1023901597/1024000000:ℚ) (9998476946470,9998476946473) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw413,pw413,![pw431,pw432,pw433,pw433]⟩

private def pw434 := cornerPower (2-qHi) (2-qLo) (1024/1017:ℚ) (10028509684893,10028509684897) (by decide +kernel)

private def gap53Cap : ℚ := cornerBlendUpper qHi (1017/1024:ℚ) (509/512:ℚ) pw434.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((1017/1024:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw434 (B:=(1017/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100001 : CornerCheck form profiles criticalQ box_111111111111111100001 :=
  cornerCheck_sharp box_111111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt94 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap53Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private theorem check_11111111111111110000 : CornerCheck form profiles criticalQ box_11111111111111110000 :=
  cornerCheck_split box_11111111111111110000 false check_111111111111111100000 check_111111111111111100001

private def box_11111111111111110001 : RayRectangle := box_1111111111111111000.half true true

private def pw435 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (254645529/256000000:ℚ) (9916271047727,9916271047731) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (254354471/256000000:ℚ) (9898312730769,9898312730773) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (256354471/256000000:ℚ) (10021955106597,10021955106600) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (255354471/256000000:ℚ) (9960063109024,9960063109027) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw343,pw435,![pw436,pw437,pw438,pw439]⟩

private def pw440 := cornerPower qLo qHi (1019323859/1024000000:ℚ) (9927718722188,9927718722192) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (1018676141/1024000000:ℚ) (9917721910713,9917721910717) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (1024676141/1024000000:ℚ) (10010467432360,10010467432363) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (1022676141/1024000000:ℚ) (9979516862166,9979516862169) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw413,pw435,![pw440,pw441,pw442,pw443]⟩

private def pw444 := cornerPower (2-qHi) (2-qLo) (512/509:ℚ) (10024419897030,10024419897033) (by decide +kernel)

private def gap54Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (255/256:ℚ) pw444.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw444 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110001 : CornerCheck form profiles criticalQ box_11111111111111110001 :=
  cornerCheck_sharp box_11111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt97 pt96 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap52Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private theorem check_1111111111111111000 : CornerCheck form profiles criticalQ box_1111111111111111000 :=
  cornerCheck_split box_1111111111111111000 true check_11111111111111110000 check_11111111111111110001

private def box_1111111111111111001 : RayRectangle := box_111111111111111100.half false true

private def box_11111111111111110010 : RayRectangle := box_1111111111111111001.half true false

private def pw445 := cornerPower qLo qHi (101761469/102400000:ℚ) (9901347625973,9901347625977) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (101838531/102400000:ℚ) (9913234464951,9913234464955) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (102238531/102400000:ℚ) (9975019115872,9975019115875) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (102638531/102400000:ℚ) (10036945330478,10036945330481) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw435,pw343,![pw445,pw446,pw447,pw448]⟩

private def pw449 := cornerPower qLo qHi (509420073/512000000:ℚ) (9920252795189,9920252795192) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (509579927/512000000:ℚ) (9925187134844,9925187134848) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (511579927/512000000:ℚ) (9986999215547,9986999215550) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (512579927/512000000:ℚ) (10017958339939,10017958339942) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw435,pw413,![pw449,pw450,pw451,pw452]⟩

private theorem check_11111111111111110010 : CornerCheck form profiles criticalQ box_11111111111111110010 :=
  cornerCheck_sharp box_11111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt96 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap54Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_11111111111111110011 : RayRectangle := box_1111111111111111001.half true true

private def box_111111111111111100110 : RayRectangle := box_11111111111111110011.half false false

private def box_1111111111111111001100 : RayRectangle := box_111111111111111100110.half true false

private def box_11111111111111110011000 : RayRectangle := box_1111111111111111001100.half false false

private def pw453 := cornerPower qLo qHi (1019/1024:ℚ) (9922719851816,9922719851820) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (1018711131/1024000000:ℚ) (9918261847713,9918261847717) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (1018288869/1024000000:ℚ) (9911746571202,9911746571206) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (1024288869/1024000000:ℚ) (10004471526438,10004471526441) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (1023288869/1024000000:ℚ) (9988995244052,9988995244055) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw413,pw453,![pw454,pw455,pw456,pw457]⟩

private def pw458 := cornerPower qLo qHi (2037/2048:ℚ) (9915004011947,9915004011950) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (814627071/819200000:ℚ) (9911668966663,9911668966666) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (814572929/819200000:ℚ) (9910624889024,9910624889028) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (818972929/819200000:ℚ) (9995607057601,9995607057604) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (819372929/819200000:ℚ) (10003345982692,10003345982695) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw458,pw413,![pw459,pw460,pw461,pw462]⟩

private def pw463 := cornerPower qLo qHi (4075586267/4096000000:ℚ) (9921123521304,9921123521308) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (4074413733/4096000000:ℚ) (9916599979004,9916599979008) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (4096413733/4096000000:ℚ) (10001601002594,10001601002597) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (4094413733/4096000000:ℚ) (9993862575888,9993862575891) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw458,pw453,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap55Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (2037/2048:ℚ) pw444.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((2037/2048:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw444 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (1019/1024:ℚ) pw444.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((1019/1024:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw444 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110011000 : CornerCheck form profiles criticalQ box_11111111111111110011000 :=
  cornerCheck_sharp box_11111111111111110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt101 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_11111111111111110011001 : RayRectangle := box_1111111111111111001100.half false true

private def pw468 := cornerPower qLo qHi (2036938549/2048000000:ℚ) (9914529938119,9914529938123) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (2037061451/2048000000:ℚ) (9915478094140,9915478094143) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (2047061451/2048000000:ℚ) (9992737472808,9992737472811) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (2049061451/2048000000:ℚ) (10008215893751,10008215893754) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw453,pw413,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (407632801/409600000:ℚ) (9923985499569,9923985499572) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (407567199/409600000:ℚ) (9921454263642,9921454263645) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (409567199/409600000:ℚ) (9998730782779,9998730782782) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw453,pw453,![pw472,pw473,pw474,pw474]⟩

private def pw475 := cornerPower (2-qHi) (2-qLo) (2048/2037:ℚ) (10022377134288,10022377134292) (by decide +kernel)

private def gap57Cap : ℚ := cornerBlendUpper qHi (2037/2048:ℚ) (1019/1024:ℚ) pw475.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((2037/2048:ℚ):ℝ) ((1019/1024:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw475 (B:=(2037/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110011001 : CornerCheck form profiles criticalQ box_11111111111111110011001 :=
  cornerCheck_sharp box_11111111111111110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt103 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap57Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private theorem check_1111111111111111001100 : CornerCheck form profiles criticalQ box_1111111111111111001100 :=
  cornerCheck_split box_1111111111111111001100 false check_11111111111111110011000 check_11111111111111110011001

private def box_1111111111111111001101 : RayRectangle := box_111111111111111100110.half true true

private def pw476 := cornerPower qLo qHi (2039389461/2048000000:ℚ) (9933444387233,9933444387237) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (2038610539/2048000000:ℚ) (9927431761994,9927431761997) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (2048610539/2048000000:ℚ) (10004725418904,10004725418907) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (2046610539/2048000000:ℚ) (9989248991493,9989248991496) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw453,pw435,![pw476,pw477,pw478,pw479]⟩

private def pw480 := cornerPower (2-qHi) (2-qLo) (1024/1019:ℚ) (10020335790094,10020335790098) (by decide +kernel)

private def gap58Cap : ℚ := cornerBlendUpper qHi (1019/1024:ℚ) (255/256:ℚ) pw480.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((1019/1024:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw480 (B:=(1019/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111001101 : CornerCheck form profiles criticalQ box_1111111111111111001101 :=
  cornerCheck_sharp box_1111111111111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt98 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap56Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private theorem check_111111111111111100110 : CornerCheck form profiles criticalQ box_111111111111111100110 :=
  cornerCheck_split box_111111111111111100110 true check_1111111111111111001100 check_1111111111111111001101

private def box_111111111111111100111 : RayRectangle := box_11111111111111110011.half false true

private def box_1111111111111111001110 : RayRectangle := box_111111111111111100111.half true false

private def pw481 := cornerPower qLo qHi (509726437/512000000:ℚ) (9929710370026,9929710370029) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (509773563/512000000:ℚ) (9931165462975,9931165462978) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (511773563/512000000:ℚ) (9992991255330,9992991255333) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (512273563/512000000:ℚ) (10008469821283,10008469821286) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw435,pw453,![pw481,pw482,pw483,pw484]⟩

private theorem check_1111111111111111001110 : CornerCheck form profiles criticalQ box_1111111111111111001110 :=
  cornerCheck_sharp box_1111111111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt105 pt100 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap58Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_1111111111111111001111 : RayRectangle := box_111111111111111100111.half true true

private def box_11111111111111110011110 : RayRectangle := box_1111111111111111001111.half false false

private def pw485 := cornerPower qLo qHi (2039/2048:ℚ) (9930437906664,9930437906667) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (4077069753/4096000000:ℚ) (9926847782484,9926847782487) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (4076930247/4096000000:ℚ) (9926309425003,9926309425006) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (4094930247/4096000000:ℚ) (9995860867017,9995860867020) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (4096930247/4096000000:ℚ) (10003599864615,10003599864618) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw485,pw453,![pw486,pw487,pw488,pw489]⟩

private def pw490 := cornerPower qLo qHi (815904133/819200000:ℚ) (9936307676629,9936307676633) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (815695867/819200000:ℚ) (9932288002568,9932288002571) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (819295867/819200000:ℚ) (10001854868171,10001854868174) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (818895867/819200000:ℚ) (9994116368955,9994116368958) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw485,pw435,![pw490,pw491,pw492,pw493]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (1019/1024:ℚ) (2039/2048:ℚ) pw480.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((1019/1024:ℚ):ℝ) ((2039/2048:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw480 (B:=(1019/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110011110 : CornerCheck form profiles criticalQ box_11111111111111110011110 :=
  cornerCheck_sharp box_11111111111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt106 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap59Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_11111111111111110011111 : RayRectangle := box_1111111111111111001111.half false true

private def pw494 := cornerPower qLo qHi (510032801/512000000:ℚ) (9939171270576,9939171270580) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (509967199/512000000:ℚ) (9937145119615,9937145119619) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (511967199/512000000:ℚ) (9998984621467,9998984621470) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw435,pw435,![pw494,pw495,pw496,pw496]⟩

private def pw497 := cornerPower (2-qHi) (2-qLo) (2048/2039:ℚ) (10018295862768,10018295862772) (by decide +kernel)

private def gap60Cap : ℚ := cornerBlendUpper qHi (2039/2048:ℚ) (255/256:ℚ) pw497.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((2039/2048:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw497 (B:=(2039/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110011111 : CornerCheck form profiles criticalQ box_11111111111111110011111 :=
  cornerCheck_sharp box_11111111111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt109 pt107 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap60Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private theorem check_1111111111111111001111 : CornerCheck form profiles criticalQ box_1111111111111111001111 :=
  cornerCheck_split box_1111111111111111001111 false check_11111111111111110011110 check_11111111111111110011111

private theorem check_111111111111111100111 : CornerCheck form profiles criticalQ box_111111111111111100111 :=
  cornerCheck_split box_111111111111111100111 true check_1111111111111111001110 check_1111111111111111001111

private theorem check_11111111111111110011 : CornerCheck form profiles criticalQ box_11111111111111110011 :=
  cornerCheck_split box_11111111111111110011 false check_111111111111111100110 check_111111111111111100111

private theorem check_1111111111111111001 : CornerCheck form profiles criticalQ box_1111111111111111001 :=
  cornerCheck_split box_1111111111111111001 true check_11111111111111110010 check_11111111111111110011

private theorem check_111111111111111100 : CornerCheck form profiles criticalQ box_111111111111111100 :=
  cornerCheck_split box_111111111111111100 false check_1111111111111111000 check_1111111111111111001

private def box_111111111111111101 : RayRectangle := box_11111111111111110.half true true

private def pw498 := cornerPower qLo qHi (511258257/512000000:ℚ) (9977048113332,9977048113335) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (510741743/512000000:ℚ) (9961077027091,9961077027095) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (512741743/512000000:ℚ) (10022971345376,10022971345379) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw435,pw11,![pw498,pw499,pw500,pw499]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw409.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw409 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw501 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap62Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw501.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw501 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111101 : CornerCheck form profiles criticalQ box_111111111111111101 :=
  cornerCheck_sharp box_111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt90 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_split box_11111111111111110 true check_111111111111111100 check_111111111111111101

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half false true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half true false

private def pw502 := cornerPower qLo qHi (31923409/32000000:ℚ) (9962090983250,9962090983253) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (31951591/32000000:ℚ) (9976033595563,9976033595567) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (32076591/32000000:ℚ) (10037962129971,10037962129974) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw11,pw435,![pw502,pw503,pw503,pw504]⟩

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt110 pt91 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap62Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half true true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half false false

private def box_11111111111111111100 : RayRectangle := box_1111111111111111110.half true false

private def box_111111111111111111000 : RayRectangle := box_11111111111111111100.half false false

private def box_1111111111111111110000 : RayRectangle := box_111111111111111111000.half true false

private def box_11111111111111111100000 : RayRectangle := box_1111111111111111110000.half false false

private def pw505 := cornerPower qLo qHi (1021/1024:ℚ) (9953605356567,9953605356570) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (102067833/102400000:ℚ) (9948635496010,9948635496013) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (102032167/102400000:ℚ) (9943126104556,9943126104560) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (102432167/102400000:ℚ) (10004979313747,10004979313750) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (102332167/102400000:ℚ) (9989502741314,9989502741317) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw435,pw505,![pw506,pw507,pw508,pw509]⟩

private def pw510 := cornerPower qLo qHi (2041/2048:ℚ) (9945880659490,9945880659493) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (4081004151/4096000000:ℚ) (9942035169052,9942035169055) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (4080995849/4096000000:ℚ) (9942003113023,9942003113026) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (4094995849/4096000000:ℚ) (9996114678812,9996114678815) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (4096995849/4096000000:ℚ) (10003853748916,10003853748919) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw510,pw435,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower qLo qHi (4083455063/4096000000:ℚ) (9951500400564,9951500400567) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (4082544937/4096000000:ℚ) (9947985176731,9947985176734) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (4096544937/4096000000:ℚ) (10002108736127,10002108736130) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (4094544937/4096000000:ℚ) (9994370164401,9994370164404) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw510,pw505,![pw515,pw516,pw517,pw518]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (2041/2048:ℚ) pw501.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((2041/2048:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw501 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap64Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1021/1024:ℚ) pw501.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1021/1024:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw501 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111100000 : CornerCheck form profiles criticalQ box_11111111111111111100000 :=
  cornerCheck_sharp box_11111111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt113 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private def box_11111111111111111100001 : RayRectangle := box_1111111111111111110000.half false true

private def pw519 := cornerPower qLo qHi (2040872947/2048000000:ℚ) (9944899372033,9944899372036) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (2041127053/2048000000:ℚ) (9946861982679,9946861982683) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (2047127053/2048000000:ℚ) (9993245040231,9993245040234) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (2049127053/2048000000:ℚ) (10008723751192,10008723751195) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw505,pw435,![pw519,pw520,pw521,pw522]⟩

private def pw523 := cornerPower qLo qHi (2042098403/2048000000:ℚ) (9954365609547,9954365609551) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (2041901597/2048000000:ℚ) (9952845125017,9952845125020) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (2047901597/2048000000:ℚ) (9999238462532,9999238462535) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw505,pw505,![pw523,pw524,pw525,pw525]⟩

private def pw526 := cornerPower (2-qHi) (2-qLo) (2048/2041:ℚ) (10014220252012,10014220252015) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (2041/2048:ℚ) (1021/1024:ℚ) pw526.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((2041/2048:ℚ):ℝ) ((1021/1024:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw526 (B:=(2041/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111100001 : CornerCheck form profiles criticalQ box_11111111111111111100001 :=
  cornerCheck_sharp box_11111111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap65Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private theorem check_1111111111111111110000 : CornerCheck form profiles criticalQ box_1111111111111111110000 :=
  cornerCheck_split box_1111111111111111110000 false check_11111111111111111100000 check_11111111111111111100001

private def box_1111111111111111110001 : RayRectangle := box_111111111111111111000.half true true

private def pw527 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (510645529/512000000:ℚ) (9958103045499,9958103045502) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (510354471/512000000:ℚ) (9949108417589,9949108417592) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (512354471/512000000:ℚ) (10010975331964,10010975331967) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (511354471/512000000:ℚ) (9980024181650,9980024181653) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw435,pw527,![pw528,pw529,pw530,pw531]⟩

private def pw532 := cornerPower qLo qHi (2043323859/2048000000:ℚ) (9963835170615,9963835170619) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (2042676141/2048000000:ℚ) (9958829595105,9958829595108) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (2048676141/2048000000:ℚ) (10005233210969,10005233210972) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (2046676141/2048000000:ℚ) (9989756493513,9989756493516) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw505,pw527,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower (2-qHi) (2-qLo) (1024/1021:ℚ) (10012184565234,10012184565237) (by decide +kernel)

private def gap66Cap : ℚ := cornerBlendUpper qHi (1021/1024:ℚ) (511/512:ℚ) pw536.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((1021/1024:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw536 (B:=(1021/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110001 : CornerCheck form profiles criticalQ box_1111111111111111110001 :=
  cornerCheck_sharp box_1111111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt118 pt117 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap64Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel)

private theorem check_111111111111111111000 : CornerCheck form profiles criticalQ box_111111111111111111000 :=
  cornerCheck_split box_111111111111111111000 true check_1111111111111111110000 check_1111111111111111110001

private def box_111111111111111111001 : RayRectangle := box_11111111111111111100.half false true

private def box_1111111111111111110010 : RayRectangle := box_111111111111111111001.half true false

private def pw537 := cornerPower qLo qHi (204161469/204800000:ℚ) (9950628691420,9950628691423) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (204238531/204800000:ℚ) (9956582350290,9956582350293) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (204638531/204800000:ℚ) (9987506675380,9987506675383) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (205038531/204800000:ℚ) (10018466379779,10018466379782) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw527,pw435,![pw537,pw538,pw539,pw540]⟩

private def pw541 := cornerPower qLo qHi (1021420073/1024000000:ℚ) (9960096940711,9960096940714) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (1021579927/1024000000:ℚ) (9962567649471,9962567649474) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (1023579927/1024000000:ℚ) (9993498827510,9993498827513) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (1024579927/1024000000:ℚ) (10008977683480,10008977683483) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw527,pw505,![pw541,pw542,pw543,pw544]⟩

private theorem check_1111111111111111110010 : CornerCheck form profiles criticalQ box_1111111111111111110010 :=
  cornerCheck_sharp box_1111111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt117 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap66Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private def box_1111111111111111110011 : RayRectangle := box_111111111111111111001.half true true

private def box_11111111111111111100110 : RayRectangle := box_1111111111111111110011.half false false

private def box_111111111111111111001100 : RayRectangle := box_11111111111111111100110.half true false

private def box_1111111111111111110011000 : RayRectangle := box_111111111111111111001100.half false false

private def pw545 := cornerPower qLo qHi (2043/2048:ℚ) (9961332266820,9961332266823) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (2042711131/2048000000:ℚ) (9959099974689,9959099974692) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (2042288869/2048000000:ℚ) (9955837194105,9955837194108) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (2048288869/2048000000:ℚ) (10002235670996,10002235670999) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (2047288869/2048000000:ℚ) (9994497063016,9994497063019) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw505,pw545,![pw546,pw547,pw548,pw549]⟩

private def pw550 := cornerPower qLo qHi (4085/4096:ℚ) (9957468535074,9957468535078) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (1633827071/1638400000:ℚ) (9955798328193,9955798328196) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (1633772929/1638400000:ℚ) (9955275427666,9955275427669) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (1638172929/1638400000:ℚ) (9997803439751,9997803439754) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (1638572929/1638400000:ℚ) (10001672939704,10001672939707) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw550,pw505,![pw551,pw552,pw553,pw554]⟩

private def pw555 := cornerPower qLo qHi (8171586267/8192000000:ℚ) (9960532944774,9960532944777) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (8170413733/8192000000:ℚ) (9958267766354,9958267766357) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (8192413733/8192000000:ℚ) (10000800489472,10000800489475) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (8190413733/8192000000:ℚ) (9996931114113,9996931114116) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw550,pw545,![pw555,pw556,pw557,pw558]⟩

private def pw559 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap67Cap : ℚ := cornerBlendUpper qHi (1021/1024:ℚ) (4085/4096:ℚ) pw536.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((1021/1024:ℚ):ℝ) ((4085/4096:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw536 (B:=(1021/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap68Cap : ℚ := cornerBlendUpper qHi (1021/1024:ℚ) (2043/2048:ℚ) pw536.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((1021/1024:ℚ):ℝ) ((2043/2048:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw536 (B:=(1021/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110011000 : CornerCheck form profiles criticalQ box_1111111111111111110011000 :=
  cornerCheck_sharp box_1111111111111111110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt122 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private def box_1111111111111111110011001 : RayRectangle := box_111111111111111111001100.half false true

private def pw560 := cornerPower qLo qHi (4084938549/4096000000:ℚ) (9957231122937,9957231122941) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (4085061451/4096000000:ℚ) (9957705949300,9957705949304) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (4095061451/4096000000:ℚ) (9996368492986,9996368492989) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (4097061451/4096000000:ℚ) (10004107635595,10004107635598) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw545,pw505,![pw560,pw561,pw562,pw563]⟩

private def pw564 := cornerPower qLo qHi (817232801/819200000:ℚ) (9961965990948,9961965990951) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (817167199/819200000:ℚ) (9960698557571,9960698557574) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (819167199/819200000:ℚ) (9999365383957,9999365383960) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw545,pw545,![pw564,pw565,pw566,pw566]⟩

private def pw567 := cornerPower (2-qHi) (2-qLo) (4096/4085:ℚ) (10011167250765,10011167250768) (by decide +kernel)

private def gap69Cap : ℚ := cornerBlendUpper qHi (4085/4096:ℚ) (2043/2048:ℚ) pw567.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((4085/4096:ℚ):ℝ) ((2043/2048:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw567 (B:=(4085/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110011001 : CornerCheck form profiles criticalQ box_1111111111111111110011001 :=
  cornerCheck_sharp box_1111111111111111110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt124 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap69Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private theorem check_111111111111111111001100 : CornerCheck form profiles criticalQ box_111111111111111111001100 :=
  cornerCheck_split box_111111111111111111001100 false check_1111111111111111110011000 check_1111111111111111110011001

private def box_111111111111111111001101 : RayRectangle := box_11111111111111111100110.half true true

private def pw568 := cornerPower qLo qHi (4087389461/4096000000:ℚ) (9966701689681,9966701689684) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (4086610539/4096000000:ℚ) (9963691497710,9963691497714) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (4096610539/4096000000:ℚ) (10002362606461,10002362606464) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (4094610539/4096000000:ℚ) (9994623962226,9994623962229) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw545,pw527,![pw568,pw569,pw570,pw571]⟩

private def pw572 := cornerPower (2-qHi) (2-qLo) (2048/2043:ℚ) (10010150288631,10010150288634) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (2043/2048:ℚ) (511/512:ℚ) pw572.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((2043/2048:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw572 (B:=(2043/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111001101 : CornerCheck form profiles criticalQ box_111111111111111111001101 :=
  cornerCheck_sharp box_111111111111111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt119 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap68Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel)

private theorem check_11111111111111111100110 : CornerCheck form profiles criticalQ box_11111111111111111100110 :=
  cornerCheck_split box_11111111111111111100110 true check_111111111111111111001100 check_111111111111111111001101

private def box_11111111111111111100111 : RayRectangle := box_1111111111111111110011.half false true

private def box_111111111111111111001110 : RayRectangle := box_11111111111111111100111.half true false

private def pw573 := cornerPower qLo qHi (1021726437/1024000000:ℚ) (9964832311553,9964832311556) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (1021773563/1024000000:ℚ) (9965560796854,9965560796857) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (1023773563/1024000000:ℚ) (9996495400964,9996495400967) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (1024273563/1024000000:ℚ) (10004234579827,10004234579830) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw527,pw545,![pw573,pw574,pw575,pw576]⟩

private theorem check_111111111111111111001110 : CornerCheck form profiles criticalQ box_111111111111111111001110 :=
  cornerCheck_sharp box_111111111111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt126 pt121 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap70Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private def box_111111111111111111001111 : RayRectangle := box_11111111111111111100111.half true true

private def box_1111111111111111110011110 : RayRectangle := box_111111111111111111001111.half false false

private def pw577 := cornerPower qLo qHi (4087/4096:ℚ) (9965196551747,9965196551750) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (8173069753/8192000000:ℚ) (9963399113209,9963399113212) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (8172930247/8192000000:ℚ) (9963129567742,9963129567745) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (8190930247/8192000000:ℚ) (9997930354453,9997930354456) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (8192930247/8192000000:ℚ) (10001799872533,10001799872536) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw577,pw545,![pw578,pw579,pw580,pw581]⟩

private def pw582 := cornerPower qLo qHi (1635104133/1638400000:ℚ) (9968135063331,9968135063334) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (1634895867/1638400000:ℚ) (9966122777426,9966122777429) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (1638495867/1638400000:ℚ) (10000927418214,10000927418217) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (1638095867/1638400000:ℚ) (9997058024728,9997058024731) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw577,pw527,![pw582,pw583,pw584,pw585]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (2043/2048:ℚ) (4087/4096:ℚ) pw572.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((2043/2048:ℚ):ℝ) ((4087/4096:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw572 (B:=(2043/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110011110 : CornerCheck form profiles criticalQ box_1111111111111111110011110 :=
  cornerCheck_sharp box_1111111111111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt127 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap71Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel)

private def box_1111111111111111110011111 : RayRectangle := box_111111111111111111001111.half false true

private def pw586 := cornerPower qLo qHi (1022032801/1024000000:ℚ) (9969568513055,9969568513058) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (1021967199/1024000000:ℚ) (9968554276064,9968554276067) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (1023967199/1024000000:ℚ) (9999492305976,9999492305979) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw527,pw527,![pw586,pw587,pw588,pw588]⟩

private def pw589 := cornerPower (2-qHi) (2-qLo) (4096/4087:ℚ) (10009133678623,10009133678627) (by decide +kernel)

private def gap72Cap : ℚ := cornerBlendUpper qHi (4087/4096:ℚ) (511/512:ℚ) pw589.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((4087/4096:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw589 (B:=(4087/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110011111 : CornerCheck form profiles criticalQ box_1111111111111111110011111 :=
  cornerCheck_sharp box_1111111111111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt130 pt128 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap72Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel)

private theorem check_111111111111111111001111 : CornerCheck form profiles criticalQ box_111111111111111111001111 :=
  cornerCheck_split box_111111111111111111001111 false check_1111111111111111110011110 check_1111111111111111110011111

private theorem check_11111111111111111100111 : CornerCheck form profiles criticalQ box_11111111111111111100111 :=
  cornerCheck_split box_11111111111111111100111 true check_111111111111111111001110 check_111111111111111111001111

private theorem check_1111111111111111110011 : CornerCheck form profiles criticalQ box_1111111111111111110011 :=
  cornerCheck_split box_1111111111111111110011 false check_11111111111111111100110 check_11111111111111111100111

private theorem check_111111111111111111001 : CornerCheck form profiles criticalQ box_111111111111111111001 :=
  cornerCheck_split box_111111111111111111001 true check_1111111111111111110010 check_1111111111111111110011

private theorem check_11111111111111111100 : CornerCheck form profiles criticalQ box_11111111111111111100 :=
  cornerCheck_split box_11111111111111111100 false check_111111111111111111000 check_111111111111111111001

private def box_11111111111111111101 : RayRectangle := box_1111111111111111110.half true true

private def pw590 := cornerPower qLo qHi (1023258257/1024000000:ℚ) (9988521623595,9988521623598) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (1022741743/1024000000:ℚ) (9980531510652,9980531510655) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (1024741743/1024000000:ℚ) (10011483241079,10011483241082) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw527,pw11,![pw590,pw591,pw592,pw591]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw501.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw501 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw593 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap74Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw593.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw593 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111101 : CornerCheck form profiles criticalQ box_11111111111111111101 :=
  cornerCheck_sharp box_11111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt111 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel)

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_split box_1111111111111111110 true check_11111111111111111100 check_11111111111111111101

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half false true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half true false

private def pw594 := cornerPower qLo qHi (63923409/64000000:ℚ) (9981038849172,9981038849175) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (63951591/64000000:ℚ) (9988014144729,9988014144732) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (64076591/64000000:ℚ) (10018974429128,10018974429131) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw11,pw527,![pw594,pw595,pw595,pw596]⟩

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt131 pt112 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap74Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half true true

private def box_111111111111111111110 : RayRectangle := box_11111111111111111111.half false false

private def box_1111111111111111111100 : RayRectangle := box_111111111111111111110.half true false

private def box_11111111111111111111000 : RayRectangle := box_1111111111111111111100.half false false

private def box_111111111111111111110000 : RayRectangle := box_11111111111111111111000.half true false

private def box_1111111111111111111100000 : RayRectangle := box_111111111111111111110000.half false false

private def pw597 := cornerPower qLo qHi (2045/2048:ℚ) (9976792725056,9976792725059) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (204467833/204800000:ℚ) (9974305545113,9974305545117) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (204432167/204800000:ℚ) (9971548087075,9971548087078) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (204832167/204800000:ℚ) (10002489542519,10002489542522) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (204732167/204800000:ℚ) (9994750862030,9994750862033) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw527,pw597,![pw598,pw599,pw600,pw601]⟩

private def pw602 := cornerPower qLo qHi (4089/4096:ℚ) (9972926780921,9972926780924) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (8177004151/8192000000:ℚ) (9971002038850,9971002038854) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (8176995849/8192000000:ℚ) (9970985993612,9970985993615) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (8190995849/8192000000:ℚ) (9998057269750,9998057269753) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (8192995849/8192000000:ℚ) (10001926805955,10001926805958) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw602,pw527,![pw603,pw604,pw605,pw606]⟩

private def pw607 := cornerPower qLo qHi (8179455063/8192000000:ℚ) (9975739322248,9975739322251) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (8178544937/8192000000:ℚ) (9973980074111,9973980074114) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (8192544937/8192000000:ℚ) (10001054347550,10001054347553) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (8190544937/8192000000:ℚ) (9997184935937,9997184935940) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw602,pw597,![pw607,pw608,pw609,pw610]⟩

private def gap75Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (4089/4096:ℚ) pw593.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((4089/4096:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw593 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap76Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (2045/2048:ℚ) pw593.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((2045/2048:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw593 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111100000 : CornerCheck form profiles criticalQ box_1111111111111111111100000 :=
  cornerCheck_sharp box_1111111111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap75Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel)

private def box_1111111111111111111100001 : RayRectangle := box_111111111111111111110000.half false true

private def pw611 := cornerPower qLo qHi (4088872947/4096000000:ℚ) (9972435640714,9972435640717) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (4089127053/4096000000:ℚ) (9973417930055,9973417930058) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (4095127053/4096000000:ℚ) (9996622309538,9996622309541) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (4097127053/4096000000:ℚ) (10004361524653,10004361524656) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw597,pw527,![pw611,pw612,pw613,pw614]⟩

private def pw615 := cornerPower qLo qHi (4090098403/4096000000:ℚ) (9977173175441,9977173175444) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (4089901597/4096000000:ℚ) (9976412280025,9976412280028) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (4095901597/4096000000:ℚ) (9999619228590,9999619228593) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw597,pw597,![pw615,pw616,pw617,pw617]⟩

private def pw618 := cornerPower (2-qHi) (2-qLo) (4096/4089:ℚ) (10007101514158,10007101514161) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (4089/4096:ℚ) (2045/2048:ℚ) pw618.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((4089/4096:ℚ):ℝ) ((2045/2048:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw618 (B:=(4089/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111100001 : CornerCheck form profiles criticalQ box_1111111111111111111100001 :=
  cornerCheck_sharp box_1111111111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt136 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap77Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel)

private theorem check_111111111111111111110000 : CornerCheck form profiles criticalQ box_111111111111111111110000 :=
  cornerCheck_split box_111111111111111111110000 false check_1111111111111111111100000 check_1111111111111111111100001

private def box_111111111111111111110001 : RayRectangle := box_11111111111111111111000.half true true

private def pw619 := cornerPower qLo qHi (1023/1024:ℚ) (9984526272140,9984526272143) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (1022645529/1024000000:ℚ) (9979043407625,9979043407628) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (1022354471/1024000000:ℚ) (9974542229861,9974542229864) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (1024354471/1024000000:ℚ) (10005487110568,10005487110571) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (1023354471/1024000000:ℚ) (9990010248092,9990010248095) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw527,pw619,![pw620,pw621,pw622,pw623]⟩

private def pw624 := cornerPower qLo qHi (4091323859/4096000000:ℚ) (9981911540558,9981911540561) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (4090676141/4096000000:ℚ) (9979406961728,9979406961731) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (4096676141/4096000000:ℚ) (10002616479172,10002616479175) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (4094676141/4096000000:ℚ) (9994877762429,9994877762432) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw597,pw619,![pw624,pw625,pw626,pw627]⟩

private def pw628 := cornerPower (2-qHi) (2-qLo) (2048/2045:ℚ) (10006085959283,10006085959287) (by decide +kernel)

private def gap78Cap : ℚ := cornerBlendUpper qHi (2045/2048:ℚ) (1023/1024:ℚ) pw628.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((2045/2048:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw628 (B:=(2045/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110001 : CornerCheck form profiles criticalQ box_111111111111111111110001 :=
  cornerCheck_sharp box_111111111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt139 pt138 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap76Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private theorem check_11111111111111111111000 : CornerCheck form profiles criticalQ box_11111111111111111111000 :=
  cornerCheck_split box_11111111111111111111000 true check_111111111111111111110000 check_111111111111111111110001

private def box_11111111111111111111001 : RayRectangle := box_1111111111111111111100.half false true

private def box_111111111111111111110010 : RayRectangle := box_11111111111111111111001.half true false

private def pw629 := cornerPower qLo qHi (408961469/409600000:ℚ) (9975303072635,9975303072638) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (409038531/409600000:ℚ) (9978282459570,9978282459573) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (409438531/409600000:ℚ) (9993752617168,9993752617172) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (409838531/409600000:ℚ) (10009231618145,10009231618148) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw619,pw527,![pw629,pw630,pw631,pw632]⟩

private def pw633 := cornerPower qLo qHi (2045420073/2048000000:ℚ) (9980041109992,9980041109996) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (2045579927/2048000000:ℚ) (9981277348431,9981277348434) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (2047579927/2048000000:ℚ) (9996749218705,9996749218709) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (2048579927/2048000000:ℚ) (10004488470073,10004488470076) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw619,pw597,![pw633,pw634,pw635,pw636]⟩

private theorem check_111111111111111111110010 : CornerCheck form profiles criticalQ box_111111111111111111110010 :=
  cornerCheck_sharp box_111111111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt138 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap78Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel)

private def box_111111111111111111110011 : RayRectangle := box_11111111111111111111001.half true true

private def box_1111111111111111111100110 : RayRectangle := box_111111111111111111110011.half false false

private def box_11111111111111111111001100 : RayRectangle := box_1111111111111111111100110.half true false

private def box_111111111111111111110011000 : RayRectangle := box_11111111111111111111001100.half false false

private def pw637 := cornerPower qLo qHi (4091/4096:ℚ) (9980659222148,9980659222151) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (4090711131/4096000000:ℚ) (9979542254207,9979542254210) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (4090288869/4096000000:ℚ) (9977909579411,9977909579415) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (4096288869/4096000000:ℚ) (10001117812441,10001117812444) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (4095288869/4096000000:ℚ) (9997248391765,9997248391768) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw597,pw637,![pw638,pw639,pw640,pw641]⟩

private def pw642 := cornerPower qLo qHi (8181/8192:ℚ) (9978725904485,9978725904489) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (3272227071/3276800000:ℚ) (9977890130559,9977890130562) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (3272172929/3276800000:ℚ) (9977628465057,9977628465060) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (3276572929/3276800000:ℚ) (9998901697613,9998901697617) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (3276972929/3276800000:ℚ) (10000836456941,10000836456944) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw642,pw597,![pw643,pw644,pw645,pw646]⟩

private def pw647 := cornerPower qLo qHi (16363586267/16384000000:ℚ) (9980259272150,9980259272153) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (16362413733/16384000000:ℚ) (9979125831804,9979125831807) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (16384413733/16384000000:ℚ) (10000400241779,10000400241782) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (16382413733/16384000000:ℚ) (9998465513600,9998465513603) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw642,pw637,![pw647,pw648,pw649,pw650]⟩

private def pw651 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def gap79Cap : ℚ := cornerBlendUpper qHi (2045/2048:ℚ) (8181/8192:ℚ) pw628.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((2045/2048:ℚ):ℝ) ((8181/8192:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw628 (B:=(2045/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap80Cap : ℚ := cornerBlendUpper qHi (2045/2048:ℚ) (4091/4096:ℚ) pw628.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((2045/2048:ℚ):ℝ) ((4091/4096:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw628 (B:=(2045/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110011000 : CornerCheck form profiles criticalQ box_111111111111111111110011000 :=
  cornerCheck_sharp box_111111111111111111110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt143 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap79Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel)

private def box_111111111111111111110011001 : RayRectangle := box_11111111111111111111001100.half false true

private def pw652 := cornerPower qLo qHi (8180938549/8192000000:ℚ) (9978607104690,9978607104693) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (8181061451/8192000000:ℚ) (9978844704803,9978844704806) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (8191061451/8192000000:ℚ) (9998184185640,9998184185644) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (8193061451/8192000000:ℚ) (10002053739973,10002053739976) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw637,pw597,![pw652,pw653,pw654,pw655]⟩

private def pw656 := cornerPower qLo qHi (1636432801/1638400000:ℚ) (9980976309105,9980976309108) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (1636367199/1638400000:ℚ) (9980342138908,9980342138911) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (1638367199/1638400000:ℚ) (9999682690120,9999682690123) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw637,pw637,![pw656,pw657,pw658,pw658]⟩

private def pw659 := cornerPower (2-qHi) (2-qLo) (8192/8181:ℚ) (10005578313595,10005578313598) (by decide +kernel)

private def gap81Cap : ℚ := cornerBlendUpper qHi (8181/8192:ℚ) (4091/4096:ℚ) pw659.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((8181/8192:ℚ):ℝ) ((4091/4096:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw659 (B:=(8181/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110011001 : CornerCheck form profiles criticalQ box_111111111111111111110011001 :=
  cornerCheck_sharp box_111111111111111111110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt145 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap81Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel)

private theorem check_11111111111111111111001100 : CornerCheck form profiles criticalQ box_11111111111111111111001100 :=
  cornerCheck_split box_11111111111111111111001100 false check_111111111111111111110011000 check_111111111111111111110011001

private def box_11111111111111111111001101 : RayRectangle := box_1111111111111111111100110.half true true

private def pw660 := cornerPower qLo qHi (8183389461/8192000000:ℚ) (9983345721096,9983345721099) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (8182610539/8192000000:ℚ) (9981839655938,9981839655941) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (8192610539/8192000000:ℚ) (10001181277481,10001181277484) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (8190610539/8192000000:ℚ) (9997311847741,9997311847744) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw637,pw619,![pw660,pw661,pw662,pw663]⟩

private def pw664 := cornerPower (2-qHi) (2-qLo) (4096/4091:ℚ) (10005070755705,10005070755708) (by decide +kernel)

private def gap82Cap : ℚ := cornerBlendUpper qHi (4091/4096:ℚ) (1023/1024:ℚ) pw664.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((4091/4096:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw664 (B:=(4091/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111111001101 : CornerCheck form profiles criticalQ box_11111111111111111111001101 :=
  cornerCheck_sharp box_11111111111111111111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt140 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap80Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel)

private theorem check_1111111111111111111100110 : CornerCheck form profiles criticalQ box_1111111111111111111100110 :=
  cornerCheck_split box_1111111111111111111100110 true check_11111111111111111111001100 check_11111111111111111111001101

private def box_1111111111111111111100111 : RayRectangle := box_111111111111111111110011.half false true

private def box_11111111111111111111001110 : RayRectangle := box_1111111111111111111100111.half true false

private def pw665 := cornerPower qLo qHi (2045726437/2048000000:ℚ) (9982410440051,9982410440054) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (2045773563/2048000000:ℚ) (9982774917247,9982774917250) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (2047773563/2048000000:ℚ) (9998247643809,9998247643812) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (2048273563/2048000000:ℚ) (10002117207205,10002117207208) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw619,pw637,![pw665,pw666,pw667,pw668]⟩

private theorem check_11111111111111111111001110 : CornerCheck form profiles criticalQ box_11111111111111111111001110 :=
  cornerCheck_sharp box_11111111111111111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt147 pt142 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap82Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel)

private def box_11111111111111111111001111 : RayRectangle := box_1111111111111111111100111.half true true

private def box_111111111111111111110011110 : RayRectangle := box_11111111111111111111001111.half false false

private def pw669 := cornerPower qLo qHi (8183/8192:ℚ) (9982592678035,9982592678038) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (16365069753/16384000000:ℚ) (9981693365072,9981693365075) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (16364930247/16384000000:ℚ) (9981558500723,9981558500726) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (16382930247/16384000000:ℚ) (9998965157463,9998965157466) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (16384930247/16384000000:ℚ) (10000899921322,10000899921325) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw669,pw637,![pw670,pw671,pw672,pw673]⟩

private def pw674 := cornerPower qLo qHi (3273504133/3276800000:ℚ) (9984062839882,9984062839885) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (3273295867/3276800000:ℚ) (9983056085107,9983056085110) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (3276895867/3276800000:ℚ) (10000463705138,10000463705141) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (3276495867/3276800000:ℚ) (9998528972428,9998528972431) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw669,pw619,![pw674,pw675,pw676,pw677]⟩

private def gap83Cap : ℚ := cornerBlendUpper qHi (4091/4096:ℚ) (8183/8192:ℚ) pw664.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((4091/4096:ℚ):ℝ) ((8183/8192:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw664 (B:=(4091/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110011110 : CornerCheck form profiles criticalQ box_111111111111111111110011110 :=
  cornerCheck_sharp box_111111111111111111110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt148 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap83Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel)

private def box_111111111111111111110011111 : RayRectangle := box_11111111111111111111001111.half false true

private def pw678 := cornerPower qLo qHi (2046032801/2048000000:ℚ) (9984779977678,9984779977681) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (2045967199/2048000000:ℚ) (9984272568982,9984272568985) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (2047967199/2048000000:ℚ) (9999746151798,9999746151801) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw619,pw619,![pw678,pw679,pw680,pw680]⟩

private def pw681 := cornerPower (2-qHi) (2-qLo) (8192/8183:ℚ) (10004563285587,10004563285590) (by decide +kernel)

private def gap84Cap : ℚ := cornerBlendUpper qHi (8183/8192:ℚ) (1023/1024:ℚ) pw681.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((8183/8192:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw681 (B:=(8183/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110011111 : CornerCheck form profiles criticalQ box_111111111111111111110011111 :=
  cornerCheck_sharp box_111111111111111111110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt151 pt149 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw53] (by decide +kernel) (gx:=gap84Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel)

private theorem check_11111111111111111111001111 : CornerCheck form profiles criticalQ box_11111111111111111111001111 :=
  cornerCheck_split box_11111111111111111111001111 false check_111111111111111111110011110 check_111111111111111111110011111

private theorem check_1111111111111111111100111 : CornerCheck form profiles criticalQ box_1111111111111111111100111 :=
  cornerCheck_split box_1111111111111111111100111 true check_11111111111111111111001110 check_11111111111111111111001111

private theorem check_111111111111111111110011 : CornerCheck form profiles criticalQ box_111111111111111111110011 :=
  cornerCheck_split box_111111111111111111110011 false check_1111111111111111111100110 check_1111111111111111111100111

private theorem check_11111111111111111111001 : CornerCheck form profiles criticalQ box_11111111111111111111001 :=
  cornerCheck_split box_11111111111111111111001 true check_111111111111111111110010 check_111111111111111111110011

private theorem check_1111111111111111111100 : CornerCheck form profiles criticalQ box_1111111111111111111100 :=
  cornerCheck_split box_1111111111111111111100 false check_11111111111111111111000 check_11111111111111111111001

private def box_1111111111111111111101 : RayRectangle := box_111111111111111111110.half true true

private def pw682 := cornerPower qLo qHi (2047258257/2048000000:ℚ) (9994260203621,9994260203624) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (2046741743/2048000000:ℚ) (9990264005049,9990264005052) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (2048741743/2048000000:ℚ) (10005741012546,10005741012549) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw619,pw11,![pw682,pw683,pw684,pw683]⟩

private def gap85Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1023/1024:ℚ) pw593.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw593 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw685 := cornerPower (2-qHi) (2-qLo) (1024/1023:ℚ) (10004055903215,10004055903218) (by decide +kernel)

private def gap86Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (1:ℚ) pw685.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((1:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw685 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111101 : CornerCheck form profiles criticalQ box_1111111111111111111101 :=
  cornerCheck_sharp box_1111111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt132 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw53,pw34] (by decide +kernel) (gx:=gap85Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel)

private theorem check_111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111110 :=
  cornerCheck_split box_111111111111111111110 true check_1111111111111111111100 check_1111111111111111111101

private def box_111111111111111111111 : RayRectangle := box_11111111111111111111.half false true

private def box_1111111111111111111110 : RayRectangle := box_111111111111111111111.half true false

private def pw686 := cornerPower qLo qHi (127923409/128000000:ℚ) (9990517764385,9990517764388) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (127951591/128000000:ℚ) (9994006409205,9994006409208) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (128076591/128000000:ℚ) (10009485555187,10009485555190) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw11,pw619,![pw686,pw687,pw687,pw688]⟩

private theorem check_1111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt152 pt133 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw34,pw34,pw53] (by decide +kernel) (gx:=gap86Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel)

private def box_1111111111111111111111 : RayRectangle := box_111111111111111111111.half true true

private theorem check_1111111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_111111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111111 :=
  cornerCheck_split box_111111111111111111111 true check_1111111111111111111110 check_1111111111111111111111

private theorem check_11111111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111111 :=
  cornerCheck_split box_11111111111111111111 false check_111111111111111111110 check_111111111111111111111

private theorem check_1111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111 :=
  cornerCheck_split box_1111111111111111111 true check_11111111111111111110 check_11111111111111111111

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
  cornerCheck_split box_11111111 false check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 true check_11111110 check_11111111

def weights : Fin 9 → Fin 4 → ℚ := ![![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)]]

def coeffs : Fin 9 → Fin 3 → ℚ := ![![(11029699/100000000:ℚ), (44195757/100000000:ℚ), (2798409/6250000:ℚ)], ![(11029699/100000000:ℚ), (42195757/100000000:ℚ), (2923409/6250000:ℚ)], ![(9967199/100000000:ℚ), (45258257/100000000:ℚ), (2798409/6250000:ℚ)], ![(6967199/100000000:ℚ), (46758257/100000000:ℚ), (2892159/6250000:ℚ)], ![(6967199/100000000:ℚ), (46258257/100000000:ℚ), (2923409/6250000:ℚ)], ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)], ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)], ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)]]

theorem verified (x y : ℝ) (hx : ((7/8:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) (hy : ((3/4:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) (j : Fin 9) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) (cornerShift 0 center x y) := by
  have hX : box_1111111.horizontal.Contains x := hx
  have hY : box_1111111.vertical.Contains y := hy
  have H := check_1111111 x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfThinBandBox11001Chart0R1111111
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, (((7/8:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) → (((3/4:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 9 → Fin 4 → ℚ := ![![(49/100:ℚ), (639/1600:ℚ), (97/1600:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (639/1600:ℚ), (129/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (81/1600:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (639/1600:ℚ), (113/1600:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)]]
      let A : Fin 9 → Fin 3 → ℚ := ![![(11029699/100000000:ℚ), (44195757/100000000:ℚ), (2798409/6250000:ℚ)], ![(11029699/100000000:ℚ), (42195757/100000000:ℚ), (2923409/6250000:ℚ)], ![(9967199/100000000:ℚ), (45258257/100000000:ℚ), (2798409/6250000:ℚ)], ![(6967199/100000000:ℚ), (46758257/100000000:ℚ), (2892159/6250000:ℚ)], ![(6967199/100000000:ℚ), (46258257/100000000:ℚ), (2923409/6250000:ℚ)], ![(161/1600:ℚ), (719/1600:ℚ), (9/20:ℚ)], ![(161/1600:ℚ), (687/1600:ℚ), (47/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)], ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 9,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaHalfThinBandBox11001Chart0R1111111.center x y,?_⟩
  intro j
  have H := HlawkaHalfThinBandBox11001Chart0R1111111.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

