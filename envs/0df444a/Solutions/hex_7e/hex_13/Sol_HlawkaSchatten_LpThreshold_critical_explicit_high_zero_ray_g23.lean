-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:17:49.083841+00:00
-- url     : https://prove2.me/submissions/0eefa32e-97cb-4a55-8596-525f8ca6add9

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

namespace HlawkaLowerHigh23QuadraticMixedChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)]⟩,
  ⟨![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)],![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)],![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)],![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)],![(180743187858773/383328000000000:ℚ), (454335668037727/1149984000000000:ℚ), (76709384192977/574992000000000:ℚ)]⟩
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

private def box_00000 : RayRectangle := box_0000.half false false

private def box_000000 : RayRectangle := box_00000.half false false

private def box_0000000 : RayRectangle := box_000000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (31499217/33554432:ℚ) (9046749563573,9046749563582) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (35609647/33554432:ℚ) (10988039406443,10988039406453) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (757269/1048576:ℚ) (5969885081071,5969885081095) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (1019413/1048576:ℚ) (9562789862011,9562789862017) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1077739/1048576:ℚ) (10444381935689,10444381935696) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (7382629/8388608:ℚ) (8167104146853,8167104146867) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (8346011/8388608:ℚ) (9919635887372,9919635887375) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (8431205/8388608:ℚ) (10080603183017,10080603183020) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (22267639/33554432:ℚ) (5221035691437,5221035691463) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (30656247/33554432:ℚ) (8666035956449,8666035956461) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (32258313/33554432:ℚ) (9394725193838,9394725193845) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (26461943/33554432:ℚ) (6863501461398,6863501461418) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0000000 : Fin 3 → ℚ := ![(143379/2097152:ℚ), (3579813/16777216:ℚ), (-3042449/4194304:ℚ)]

private def mixed_0000000 : ℚ := (933/131072:ℚ)

private def form_0000000 : CornerBilinear := cornerBilinearOf 1 shift_0000000 mixed_0000000

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000) (cross:=mixed_0000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000) (ps:=profiles) box_0000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def box_000000100 : RayRectangle := box_00000010.half true false

private def pw23 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (2580451/4194304:ℚ) (4630517338057,4630517338084) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (4153315/4194304:ℚ) (9845552242686,9845552242690) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4235293/4194304:ℚ) (10155333206988,10155333206993) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw23,![pw24,pw25,pw26,pw24]⟩

private def pw27 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (2906257/4194304:ℚ) (5590806244881,5590806244906) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (3954833/4194304:ℚ) (9110309375037,9110309375046) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (4171631/4194304:ℚ) (9914457808430,9914457808434) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (3168401/4194304:ℚ) (6410918323703,6410918323725) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (19663853/33554432:ℚ) (4287063197520,4287063197548) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (32246765/33554432:ℚ) (9389395248940,9389395248947) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (32764947/33554432:ℚ) (9629657021611,9629657021616) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (21761005/33554432:ℚ) (5034016191576,5034016191603) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw27,pw23,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw38.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_000000100 : Fin 3 → ℚ := ![(41403/524288:ℚ), (251469/1048576:ℚ), (-180887/262144:ℚ)]

private def mixed_000000100 : ℚ := (2797/131072:ℚ)

private def form_000000100 : CornerBilinear := cornerBilinearOf 1 shift_000000100 mixed_000000100

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100) (cross:=mixed_000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100) (ps:=profiles) box_000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw20,pw22,pw39] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_000000101 : RayRectangle := box_00000010.half true true

private def box_0000001010 : RayRectangle := box_000000101.half false false

private def box_00000010100 : RayRectangle := box_0000001010.half true false

private def box_000000101000 : RayRectangle := box_00000010100.half false false

private def box_0000001010000 : RayRectangle := box_000000101000.half true false

private def pw40 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (19751971/33554432:ℚ) (4317552211739,4317552211767) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (33383459/33554432:ℚ) (9919360382414,9919360382417) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (33725405/33554432:ℚ) (10080880332415,10080880332418) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw40,![pw41,pw42,pw43,pw41]⟩

private def pw44 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (20398637/33554432:ℚ) (4543728250746,4543728250773) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (32981549/33554432:ℚ) (9730749990122,9730749990127) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (33603027/33554432:ℚ) (10022963843098,10022963843101) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (20922925/33554432:ℚ) (4730212105975,4730212106001) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw44,pw23,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (9753619/16777216:ℚ) (4233071171644,4233071171671) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (16569363/16777216:ℚ) (9804351678083,9804351678087) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (16722925/16777216:ℚ) (9948759245988,9948759245992) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (10015763/16777216:ℚ) (4414805435546,4414805435573) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw44,pw40,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-63/64:ℚ) pw54.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw56.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001010000 : Fin 3 → ℚ := ![(21933/262144:ℚ), (1053645/4194304:ℚ), (-352117/524288:ℚ)]

private def mixed_0000001010000 : ℚ := (119/4096:ℚ)

private def form_0000001010000 : CornerBilinear := cornerBilinearOf 1 shift_0000001010000 mixed_0000001010000

private theorem check_0000001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001010000) (cross:=mixed_0000001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001010000) (ps:=profiles) box_0000001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw20,pw22,pw38] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0000001010001 : RayRectangle := box_000000101000.half true true

private theorem check_0000001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010001 :=
  adaptiveCornerCheck_omitted (r:=box_0000001010001) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4195786660534,4195786660562),
    (7371682281898,7371682281942),
    (7142184228789,7142184228836)⟩,⟨(4286008282830,4286008282858),
    (7484547983565,7484547983607),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101000 :=
  adaptiveCornerCheck_split box_000000101000 true check_0000001010000 check_0000001010001

private def box_000000101001 : RayRectangle := box_00000010100.half false true

private def pw57 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (18618363/33554432:ℚ) (3931454751152,3931454751180) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (33298427/33554432:ℚ) (9879344726315,9879344726319) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (33286149/33554432:ℚ) (9873571691180,9873571691184) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (19142651/33554432:ℚ) (4108363493327,4108363493355) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw44,pw57,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (20153687/33554432:ℚ) (4457554085606,4457554085633) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (32736599/33554432:ℚ) (9616455231052,9616455231058) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (33323689/33554432:ℚ) (9891226670002,9891226670005) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (21202263/33554432:ℚ) (4830696051584,4830696051611) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw62,pw23,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (1148371/2097152:ℚ) (3849964416789,3849964416817) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (2065875/2097152:ℚ) (9764651379736,9764651379740) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2062893/2097152:ℚ) (9742321010428,9742321010433) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (1213907/2097152:ℚ) (4203967813804,4203967813831) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw62,pw57,![pw67,pw68,pw69,pw70]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw19.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw71.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_000000101001 : Fin 3 → ℚ := ![(2803/32768:ℚ), (4270753/16777216:ℚ), (-698749/1048576:ℚ)]

private def mixed_000000101001 : ℚ := (523/16384:ℚ)

private def form_000000101001 : CornerBilinear := cornerBilinearOf 1 shift_000000101001 mixed_000000101001

private theorem check_000000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000101001) (cross:=mixed_000000101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000101001) (ps:=profiles) box_000000101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw20,pw22,pw72] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_00000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100 :=
  adaptiveCornerCheck_split box_00000010100 false check_000000101000 check_000000101001

private def box_00000010101 : RayRectangle := box_0000001010.half true true

private def box_000000101010 : RayRectangle := box_00000010101.half false false

private theorem check_000000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101010 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_000000101010) (main:=1) ![(255621/262144:ℚ), (1:ℚ), (345901/1048576:ℚ)] ![(1:ℚ), (1:ℚ), (421659/1048576:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private def box_000000101011 : RayRectangle := box_00000010101.half false true

private def box_0000001010110 : RayRectangle := box_000000101011.half true false

private def pw73 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (17732157/33554432:ℚ) (3639015402276,3639015402304) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (33460797/33554432:ℚ) (9955807093016,9955807093020) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (33123779/33554432:ℚ) (9797343602156,9797343602160) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (18256445/33554432:ℚ) (3811018279962,3811018279990) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw44,pw73,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (1093003/2097152:ℚ) (3559934873945,3559934873972) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (2076043/2097152:ℚ) (9840935044732,9840935044737) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (2052725/2097152:ℚ) (9666321064024,9666321064029) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (1158539/2097152:ℚ) (3904133427189,3904133427217) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw62,pw73,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw82.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001010110 : Fin 3 → ℚ := ![(23441/262144:ℚ), (2202791/8388608:ℚ), (-85471/131072:ℚ)]

private def mixed_0000001010110 : ℚ := (159/4096:ℚ)

private def form_0000001010110 : CornerBilinear := cornerBilinearOf 1 shift_0000001010110 mixed_0000001010110

private theorem check_0000001010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001010110) (cross:=mixed_0000001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001010110) (ps:=profiles) box_0000001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt13 pt12 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw20,pw20,pw56] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_0000001010111 : RayRectangle := box_000000101011.half true true

private def box_00000010101110 : RayRectangle := box_0000001010111.half false false

private theorem check_00000010101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010101110 :=
  adaptiveCornerCheck_omitted (r:=box_00000010101110) (main:=1) ![⟨(9692210209335,9692210209340),
    (9908301040253,9908301040258),
    (9862225117251,9862225117256)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3499936163738,3499936163766),
    (6907329645557,6907329645606),
    (6666666666663,6666666666715)⟩,⟨(3712375823483,3712375823511),
    (7083989352498,7083989352546),
    (6787754984220,6787754984271)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010101111 : RayRectangle := box_0000001010111.half false true

private def pw83 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (8805049/16777216:ℚ) (3599393525167,3599393525195) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (16669369/16777216:ℚ) (9898307449523,9898307449527) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (16491847/16777216:ℚ) (9731753056827,9731753056831) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (9198265/16777216:ℚ) (3857470662469,3857470662497) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw83,pw73,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (2090863/4194304:ℚ) (3317503797623,3317503797650) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (4188015/4194304:ℚ) (9976245267718,9976245267721) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (4102289/4194304:ℚ) (9654527471650,9654527471655) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (2189167/4194304:ℚ) (3568097272419,3568097272447) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw83,pw88,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (4151259/8388608:ℚ) (3279276186662,3279276186690) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (8345563/8388608:ℚ) (9918791956322,9918791956326) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (8169509/8388608:ℚ) (9589203354433,9589203354439) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (4413403/8388608:ℚ) (3613500347820,3613500347847) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw62,pw88,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-125/128:ℚ) (-31/32:ℚ) pw19.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-125/128:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-17/32:ℚ) (-1/2:ℚ) pw98.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-17/32:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010101111 : Fin 3 → ℚ := ![(3029/32768:ℚ), (1125879/4194304:ℚ), (-84039/131072:ℚ)]

private def mixed_00000010101111 : ℚ := (91/2048:ℚ)

private def form_00000010101111 : CornerBilinear := cornerBilinearOf 1 shift_00000010101111 mixed_00000010101111

private theorem check_00000010101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010101111) (cross:=mixed_00000010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010101111) (ps:=profiles) box_00000010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw20,pw20,pw71] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0000001010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010111 :=
  adaptiveCornerCheck_split box_0000001010111 false check_00000010101110 check_00000010101111

private theorem check_000000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101011 :=
  adaptiveCornerCheck_split box_000000101011 true check_0000001010110 check_0000001010111

private theorem check_00000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010101 :=
  adaptiveCornerCheck_split box_00000010101 false check_000000101010 check_000000101011

private theorem check_0000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010 :=
  adaptiveCornerCheck_split box_0000001010 true check_00000010100 check_00000010101

private def box_0000001011 : RayRectangle := box_000000101.half false true

private def pw99 := cornerPower qLo qHi (2014711/4194304:ℚ) (3128046594491,3128046594519) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (4111863/4194304:ℚ) (9690264088575,9690264088580) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (4014601/4194304:ℚ) (9329490998748,9329490998755) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (2276855/4194304:ℚ) (3797262042206,3797262042233) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw27,pw88,![pw99,pw100,pw101,pw102]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw98.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001011 : Fin 3 → ℚ := ![(11721/131072:ℚ), (1097031/4194304:ℚ), (-1374433/2097152:ℚ)]

private def mixed_0000001011 : ℚ := (1243/32768:ℚ)

private def form_0000001011 : CornerBilinear := cornerBilinearOf 1 shift_0000001011 mixed_0000001011

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001011) (cross:=mixed_0000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001011) (ps:=profiles) box_0000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt17 pt6 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw20,pw20,pw72] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def pw103 := cornerPower qLo qHi (15143639/33554432:ℚ) (2833768196903,2833768196930) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (31920855/33554432:ℚ) (9239433447575,9239433447583) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (30993705/33554432:ℚ) (8817717976523,8817717976534) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (19337943/33554432:ℚ) (4174992349500,4174992349527) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw88,![pw103,pw104,pw105,pw106]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw98.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw107 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw108 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_00000011 : Fin 3 → ℚ := ![(91263/1048576:ℚ), (4270473/16777216:ℚ), (-21973/32768:ℚ)]

private def mixed_00000011 : ℚ := (523/16384:ℚ)

private def form_00000011 : CornerBilinear := cornerBilinearOf 1 shift_00000011 mixed_00000011

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011) (cross:=mixed_00000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011) (ps:=profiles) box_00000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt18 pt3 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw20,pw20,pw108] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw109 := cornerPower qLo qHi (27561815/33554432:ℚ) (7321119739562,7321119739580) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (31158441/33554432:ℚ) (8892116504672,8892116504682) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (35950423/33554432:ℚ) (11155168791434,11155168791445) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw109,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (6599291/16777216:ℚ) (2278963387724,2278963387749) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (14987899/16777216:ℚ) (8363150317471,8363150317484) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (14372229/16777216:ℚ) (7825232108982,7825232108998) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (10793595/16777216:ℚ) (4970435536302,4970435536328) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw88,![pw112,pw113,pw114,pw115]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw116 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw98.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_000001 : Fin 3 → ℚ := ![(175739/2097152:ℚ), (4084087/16777216:ℚ), (-5832761/8388608:ℚ)]

private def mixed_000001 : ℚ := (5911/262144:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw19,pw20,pw118] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw119 := cornerPower qLo qHi (5880081/8388608:ℚ) (5694162261416,5694162261440) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (6702831/8388608:ℚ) (7007684147526,7007684147546) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (10074385/8388608:ℚ) (13367491530216,13367491530245) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw88,pw0,![pw119,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (9326083/33554432:ℚ) (1314257990596,1314257990617) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (26103299/33554432:ℚ) (6716649985288,6716649985309) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (24228349/33554432:ℚ) (5968222165807,5968222165831) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw88,pw88,![pw122,pw123,pw124,pw123]⟩

private def pw125 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_00001 : Fin 3 → ℚ := ![(490797/4194304:ℚ), (1125511/4194304:ℚ), (-5467649/8388608:ℚ)]

private def mixed_00001 : ℚ := (5281/65536:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw117,pw37,pw126] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def box_000100 : RayRectangle := box_00010.half false false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private def box_000100000 : RayRectangle := box_00010000.half false false

private def box_0001000000 : RayRectangle := box_000100000.half true false

private def box_00010000000 : RayRectangle := box_0001000000.half false false

private def box_000100000000 : RayRectangle := box_00010000000.half false false

private theorem check_000100000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000000 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_000100000000) (main:=1) ![(255621/262144:ℚ), (1:ℚ), (4365/16384:ℚ)] ![(1:ℚ), (1:ℚ), (349921/1048576:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private def box_000100000001 : RayRectangle := box_00010000000.half false true

private def box_0001000000010 : RayRectangle := box_000100000001.half true false

private def box_00010000000100 : RayRectangle := box_0001000000010.half false false

private theorem check_00010000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000100 :=
  adaptiveCornerCheck_omitted (r:=box_00010000000100) (main:=1) ![⟨(9692210209335,9692210209340),
    (9908301040253,9908301040258),
    (9862225117251,9862225117256)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3169748692871,3169748692899),
    (6666666666663,6666666666715),
    (6419674209098,6419674209153)⟩,⟨(3374702610724,3374702610752),
    (6847727501586,6847727501636),
    (6543997301413,6543997301466)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000000101 : RayRectangle := box_0001000000010.half false true

private def box_000100000001010 : RayRectangle := box_00010000000101.half true false

private theorem check_000100000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000001010 :=
  adaptiveCornerCheck_omitted (r:=box_000100000001010) (main:=1) ![⟨(9570091093206,9570091093212),
    (9862225117251,9862225117256),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3251161278831,3251161278859),
    (6666666666663,6666666666715),
    (6543997301413,6543997301466)⟩,⟨(3542053937823,3542053937850),
    (6907329645557,6907329645606),
    (6727404127041,6727404127093)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100000001011 : RayRectangle := box_00010000000101.half true true

private theorem check_000100000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000001011 :=
  adaptiveCornerCheck_omitted (r:=box_000100000001011) (main:=1) ![⟨(9570091093206,9570091093212),
    (9862225117251,9862225117256),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3089100635975,3089100636003),
    (6543997301413,6543997301466),
    (6419674209098,6419674209153)⟩,⟨(3374702610724,3374702610752),
    (6787754984220,6787754984271),
    (6605534026833,6605534026886)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000101 :=
  adaptiveCornerCheck_split box_00010000000101 true check_000100000001010 check_000100000001011

private theorem check_0001000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000010 :=
  adaptiveCornerCheck_split box_0001000000010 false check_00010000000100 check_00010000000101

private def box_0001000000011 : RayRectangle := box_000100000001.half true true

private theorem check_0001000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000011 :=
  adaptiveCornerCheck_omitted (r:=box_0001000000011) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2851796025968,2851796025995),
    (6419674209098,6419674209153),
    (6165745954114,6165745954171)⟩,⟨(3089100635975,3089100636003),
    (6666666666663,6666666666715),
    (6293618815931,6293618815987)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000001 :=
  adaptiveCornerCheck_split box_000100000001 true check_0001000000010 check_0001000000011

private theorem check_00010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000 :=
  adaptiveCornerCheck_split box_00010000000 false check_000100000000 check_000100000001

private def box_00010000001 : RayRectangle := box_0001000000.half false true

private def box_000100000010 : RayRectangle := box_00010000001.half false false

private def box_0001000000100 : RayRectangle := box_000100000010.half true false

private def box_00010000001000 : RayRectangle := box_0001000000100.half false false

private def box_000100000010000 : RayRectangle := box_00010000001000.half true false

private def pw127 := cornerPower qLo qHi (31/64:ℚ) (3169748692871,3169748692899) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (16164665/33554432:ℚ) (3142509137280,3142509137307) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (33466169/33554432:ℚ) (9958340561928,9958340561932) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (32594119/33554432:ℚ) (9550202951860,9550202951866) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (17213241/33554432:ℚ) (3471679232422,3471679232449) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw62,pw127,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (4120795/8388608:ℚ) (3241216082470,3241216082498) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (8315099/8388608:ℚ) (9861466845619,9861466845623) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (8134437/8388608:ℚ) (9524037496796,9524037496802) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (4448475/8388608:ℚ) (3659118866369,3659118866396) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw132,pw88,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (8021455/16777216:ℚ) (3105075948796,3105075948823) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (16672207/16777216:ℚ) (9900978578056,9900978578059) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (16226865/16777216:ℚ) (9485088462004,9485088462010) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (8676815/16777216:ℚ) (3516663701705,3516663701733) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw132,pw127,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-123/128:ℚ) pw141.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-123/128:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw142 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-31/64:ℚ) pw142.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-31/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(31/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100000010000 : Fin 3 → ℚ := ![(389/4096:ℚ), (1145251/4194304:ℚ), (-165703/262144:ℚ)]

private def mixed_000100000010000 : ℚ := (101/2048:ℚ)

private def form_000100000010000 : CornerBilinear := cornerBilinearOf 1 shift_000100000010000 mixed_000100000010000

private theorem check_000100000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000010000) (cross:=mixed_000100000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000010000) (ps:=profiles) box_000100000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw20,pw20,pw82] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_000100000010001 : RayRectangle := box_00010000001000.half true true

private def pw143 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (15725085/33554432:ℚ) (3008144349500,3008144349527) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (33550877/33554432:ℚ) (9998320827755,9998320827758) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (32509411/33554432:ℚ) (9510894457217,9510894457223) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (16773661/33554432:ℚ) (3332213919860,3332213919887) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw62,pw143,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (7801719/16777216:ℚ) (2971344904940,2971344904968) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (16714615/16777216:ℚ) (9940924704855,9940924704858) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (16184457/16777216:ℚ) (9445829272385,9445829272391) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (8457079/16777216:ℚ) (3376559718282,3376559718310) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw132,pw143,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-31/64:ℚ) (-15/32:ℚ) pw152.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-31/64:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100000010001 : Fin 3 → ℚ := ![(12665/131072:ℚ), (4632433/16777216:ℚ), (-41011/65536:ℚ)]

private def mixed_000100000010001 : ℚ := (27/512:ℚ)

private def form_000100000010001 : CornerBilinear := cornerBilinearOf 1 shift_000100000010001 mixed_000100000010001

private theorem check_000100000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000010001) (cross:=mixed_000100000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000010001) (ps:=profiles) box_000100000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt27 pt26 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw20,pw20,pw82] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_00010000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001000 :=
  adaptiveCornerCheck_split box_00010000001000 true check_000100000010000 check_000100000010001

private def box_00010000001001 : RayRectangle := box_0001000000100.half false true

private def pw153 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2045167/4194304:ℚ) (3203323937907,3203323937935) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (4142319/4194304:ℚ) (9804270085507,9804270085511) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (4049681/4194304:ℚ) (9459030233664,9459030233671) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (2241775/4194304:ℚ) (3704952188367,3704952188395) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw153,pw88,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (15481805/33554432:ℚ) (2934717108281,2934717108308) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (33307597/33554432:ℚ) (9883657212599,9883657212603) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (32228403/33554432:ℚ) (9380922621660,9380922621667) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (17054669/33554432:ℚ) (3421125969105,3421125969133) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw153,pw143,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-123/128:ℚ) (-61/64:ℚ) pw162.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-123/128:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-15/32:ℚ) pw152.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000001001 : Fin 3 → ℚ := ![(3151/32768:ℚ), (144155/524288:ℚ), (-329501/524288:ℚ)]

private def mixed_00010000001001 : ℚ := (211/4096:ℚ)

private def form_00010000001001 : CornerBilinear := cornerBilinearOf 1 shift_00010000001001 mixed_00010000001001

private theorem check_00010000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000001001) (cross:=mixed_00010000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000001001) (ps:=profiles) box_00010000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw20,pw20,pw71] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0001000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000100 :=
  adaptiveCornerCheck_split box_0001000000100 false check_00010000001000 check_00010000001001

private def box_0001000000101 : RayRectangle := box_000100000010.half true true

private def box_00010000001010 : RayRectangle := box_0001000000101.half false false

private theorem check_00010000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001010 :=
  adaptiveCornerCheck_omitted (r:=box_00010000001010) (main:=1) ![⟨(9448544411521,9448544411527),
    (9815995952123,9815995952130),
    (9769611793167,9769611793174)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2851796025968,2851796025995),
    (6419674209098,6419674209153),
    (6165745954114,6165745954171)⟩,⟨(3210359738686,3210359738714),
    (6727404127041,6727404127093),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000001011 : RayRectangle := box_0001000000101.half false true

private def box_000100000010110 : RayRectangle := box_00010000001011.half true false

private def pw163 := cornerPower qLo qHi (29/64:ℚ) (2851796025968,2851796025995) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (15164789/33554432:ℚ) (2840043587609,2840043587636) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (33514869/33554432:ℚ) (9981318639690,9981318639693) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (32283275/33554432:ℚ) (9406250144389,9406250144396) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (16475509/33554432:ℚ) (3238825637029,3238825637057) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw132,pw163,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (15043273/33554432:ℚ) (2804058636121,2804058636148) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (33393353/33554432:ℚ) (9924020328327,9924020328330) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (32142647/33554432:ℚ) (9341390326827,9341390326834) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (16616137/33554432:ℚ) (3282751581652,3282751581680) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw153,pw163,![pw168,pw169,pw170,pw171]⟩

private def pw172 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-15/32:ℚ) (-29/64:ℚ) pw172.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-15/32:ℚ):ℝ) ((-29/64:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw172 (B:=(29/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100000010110 : Fin 3 → ℚ := ![(12949/131072:ℚ), (4692055/16777216:ℚ), (-81057/131072:ℚ)]

private def mixed_000100000010110 : ℚ := (117/2048:ℚ)

private def form_000100000010110 : CornerBilinear := cornerBilinearOf 1 shift_000100000010110 mixed_000100000010110

private theorem check_000100000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000010110) (cross:=mixed_000100000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000010110) (ps:=profiles) box_000100000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw20,pw19,pw82] (by decide +kernel) (gx:=gap20Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_000100000010111 : RayRectangle := box_00010000001011.half true true

private theorem check_000100000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000010111 :=
  adaptiveCornerCheck_omitted (r:=box_000100000010111) (main:=1) ![⟨(9327572083512,9327572083519),
    (9769611793167,9769611793174),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2774259099357,2774259099384),
    (6293618815931,6293618815987),
    (6165745954114,6165745954171)⟩,⟨(3210359738686,3210359738714),
    (6666666666663,6666666666715),
    (6482047236146,6482047236200)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001011 :=
  adaptiveCornerCheck_split box_00010000001011 true check_000100000010110 check_000100000010111

private theorem check_0001000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000101 :=
  adaptiveCornerCheck_split box_0001000000101 false check_00010000001010 check_00010000001011

private theorem check_000100000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000010 :=
  adaptiveCornerCheck_split box_000100000010 true check_0001000000100 check_0001000000101

private def box_000100000011 : RayRectangle := box_00010000001.half false true

private def pw173 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (14605601/33554432:ℚ) (2675859262513,2675859262540) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (33479969/33554432:ℚ) (9964849819024,9964849819027) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (32056031/33554432:ℚ) (9301524163709,9301524163717) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (16178465/33554432:ℚ) (3146762342452,3146762342480) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw153,pw173,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (14362871/33554432:ℚ) (2605719346946,2605719346973) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (33237239/33554432:ℚ) (9850586894722,9850586894726) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (31774473/33554432:ℚ) (9172368709437,9172368709445) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (16460023/33554432:ℚ) (3234001856413,3234001856441) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw27,pw173,![pw178,pw179,pw180,pw181]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw182 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw182.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100000011 : Fin 3 → ℚ := ![(1615/16384:ℚ), (292383/1048576:ℚ), (-651161/1048576:ℚ)]

private def mixed_000100000011 : ℚ := (459/8192:ℚ)

private def form_000100000011 : CornerBilinear := cornerBilinearOf 1 shift_000100000011 mixed_000100000011

private theorem check_000100000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100000011) (cross:=mixed_000100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100000011) (ps:=profiles) box_000100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt33 pt18 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw20,pw19,pw71] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_00010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001 :=
  adaptiveCornerCheck_split box_00010000001 false check_000100000010 check_000100000011

private theorem check_0001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000 :=
  adaptiveCornerCheck_split box_0001000000 false check_00010000000 check_00010000001

private def box_0001000001 : RayRectangle := box_000100000.half true true

private def box_00010000010 : RayRectangle := box_0001000001.half false false

private theorem check_00010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010 :=
  adaptiveCornerCheck_omitted (r:=box_00010000010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(2546421912146,2546421912172),
    (6419674209098,6419674209153),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000011 : RayRectangle := box_0001000001.half false true

private def box_000100000110 : RayRectangle := box_00010000011.half false false

private def box_0001000001100 : RayRectangle := box_000100000110.half true false

private theorem check_0001000001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001100 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001100) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2546421912146,2546421912172),
    (6165745954114,6165745954171),
    (5904169184603,5904169184663)⟩,⟨(2930118940386,2930118940413),
    (6543997301413,6543997301466),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000001101 : RayRectangle := box_000100000110.half true true

private theorem check_0001000001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001101 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001101) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩,⟨(2621566130203,2621566130229),
    (6293618815931,6293618815987),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000110 :=
  adaptiveCornerCheck_split box_000100000110 true check_0001000001100 check_0001000001101

private def box_000100000111 : RayRectangle := box_00010000011.half false true

private def box_0001000001110 : RayRectangle := box_000100000111.half true false

private def box_00010000011100 : RayRectangle := box_0001000001110.half false false

private def box_000100000111000 : RayRectangle := box_00010000011100.half true false

private def box_0001000001110000 : RayRectangle := box_000100000111000.half false false

private theorem check_0001000001110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001110000 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001110000) (main:=1) ![⟨(9237220924104,9237220924112),
    (9723070854223,9723070854231),
    (9699741024425,9699741024433)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2621566130203,2621566130229),
    (6165745954114,6165745954171),
    (6035963051015,6035963051073)⟩,⟨(3109190694502,3109190694529),
    (6574816744831,6574816744884),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000001110001 : RayRectangle := box_000100000111000.half false true

private theorem check_0001000001110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001110001 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001110001) (main:=1) ![⟨(9177167318023,9177167318031),
    (9699741024425,9699741024433),
    (9676371313717,9676371313726)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2621566130203,2621566130229),
    (6165745954114,6165745954171),
    (6035963051015,6035963051073)⟩,⟨(3149514803838,3149514803866),
    (6605534026833,6605534026886),
    (6450914209142,6450914209196)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100000111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000111000 :=
  adaptiveCornerCheck_split box_000100000111000 false check_0001000001110000 check_0001000001110001

private def box_000100000111001 : RayRectangle := box_00010000011100.half true true

private theorem check_000100000111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000111001 :=
  adaptiveCornerCheck_omitted (r:=box_000100000111001) (main:=1) ![⟨(9207176050528,9207176050536),
    (9723070854223,9723070854231),
    (9676371313717,9676371313726)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2472087343773,2472087343799),
    (6035963051015,6035963051073),
    (5904169184603,5904169184663)⟩,⟨(2969573401221,2969573401249),
    (6482047236146,6482047236200),
    (6293618815931,6293618815987)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000011100 :=
  adaptiveCornerCheck_split box_00010000011100 true check_000100000111000 check_000100000111001

private def box_00010000011101 : RayRectangle := box_0001000001110.half false true

private def pw183 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (14484227/33554432:ℚ) (2640700756436,2640700756463) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (33358595/33554432:ℚ) (9907653326378,9907653326381) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (31915261/33554432:ℚ) (9236867250425,9236867250433) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (16319235/33554432:ℚ) (3190269252717,3190269252744) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw183,pw173,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (6805933/16777216:ℚ) (2393098719668,2393098719694) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (16767405/16777216:ℚ) (9990733023145,9990733023148) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (15869523/16777216:ℚ) (9156164985061,9156164985069) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (7723437/16777216:ℚ) (2924229224171,2924229224198) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw183,pw188,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (6745395/16777216:ℚ) (2359448548337,2359448548363) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (16706867/16777216:ℚ) (9933622060990,9933622060993) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (15798989/16777216:ℚ) (9091747768209,9091747768218) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (7793971/16777216:ℚ) (2966669220621,2966669220648) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw27,pw188,![pw193,pw194,pw195,pw196]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-121/128:ℚ) (-15/16:ℚ) pw37.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-121/128:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw197 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw197.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw197 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000011101 : Fin 3 → ℚ := ![(3409/32768:ℚ), (4838633/16777216:ℚ), (-314193/524288:ℚ)]

private def mixed_00010000011101 : ℚ := (35/512:ℚ)

private def form_00010000011101 : CornerBilinear := cornerBilinearOf 1 shift_00010000011101 mixed_00010000011101

private theorem check_00010000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000011101) (cross:=mixed_00010000011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000011101) (ps:=profiles) box_00010000011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt34 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw20,pw19,pw98] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0001000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001110 :=
  adaptiveCornerCheck_split box_0001000001110 false check_00010000011100 check_00010000011101

private def box_0001000001111 : RayRectangle := box_000100000111.half true true

private theorem check_0001000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001111 :=
  adaptiveCornerCheck_omitted (r:=box_0001000001111) (main:=1) ![⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩,⟨(2774259099357,2774259099384),
    (6419674209098,6419674209153),
    (6035963051015,6035963051073)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000111 :=
  adaptiveCornerCheck_split box_000100000111 true check_0001000001110 check_0001000001111

private theorem check_00010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000011 :=
  adaptiveCornerCheck_split box_00010000011 false check_000100000110 check_000100000111

private theorem check_0001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001 :=
  adaptiveCornerCheck_split box_0001000001 false check_00010000010 check_00010000011

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_split box_000100000 true check_0001000000 check_0001000001

private def box_000100001 : RayRectangle := box_00010000.half false true

private def box_0001000010 : RayRectangle := box_000100001.half false false

private def box_00010000100 : RayRectangle := box_0001000010.half true false

private def pw198 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (15630551/33554432:ℚ) (2979532379097,2979532379125) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (32407767/33554432:ℚ) (9463805887847,9463805887853) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (31555369/33554432:ℚ) (9072323839888,9072323839896) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (18776279/33554432:ℚ) (3984437159828,3984437159855) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw198,pw88,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (13877643/33554432:ℚ) (2467579777862,2467579777889) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (32752011/33554432:ℚ) (9623631839306,9623631839312) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (31211125/33554432:ℚ) (8915958457783,8915958457793) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (17023371/33554432:ℚ) (3411180434808,3411180434836) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw198,pw173,![pw203,pw204,pw205,pw206]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw117.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw117 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000100 : Fin 3 → ℚ := ![(52423/524288:ℚ), (2350209/8388608:ℚ), (-648971/1048576:ℚ)]

private def mixed_00010000100 : ℚ := (1909/32768:ℚ)

private def form_00010000100 : CornerBilinear := cornerBilinearOf 1 shift_00010000100 mixed_00010000100

private theorem check_00010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000100) (cross:=mixed_00010000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000100) (ps:=profiles) box_00010000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt34 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw20,pw19,pw71] (by decide +kernel) (gx:=gap27Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_00010000101 : RayRectangle := box_0001000010.half true true

private def box_000100001010 : RayRectangle := box_00010000101.half false false

private def box_0001000010100 : RayRectangle := box_000100001010.half true false

private def pw207 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (14120217/33554432:ℚ) (2536291061698,2536291061725) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (32994585/33554432:ℚ) (9736846605672,9736846605677) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (31492839/33554432:ℚ) (9043846406090,9043846406099) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (16741657/33554432:ℚ) (3322142614231,3322142614259) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw207,pw173,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (13248707/33554432:ℚ) (2292696384945,2292696384971) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33171651/33554432:ℚ) (9819795472645,9819795472650) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (31315773/33554432:ℚ) (8963386372244,8963386372254) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (15870147/33554432:ℚ) (3052245206644,3052245206671) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw207,pw188,![pw212,pw213,pw214,pw215]⟩

private def pw216 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw216.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000010100 : Fin 3 → ℚ := ![(6871/65536:ℚ), (4851353/16777216:ℚ), (-313533/524288:ℚ)]

private def mixed_0001000010100 : ℚ := (571/8192:ℚ)

private def form_0001000010100 : CornerBilinear := cornerBilinearOf 1 shift_0001000010100 mixed_0001000010100

private theorem check_0001000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000010100) (cross:=mixed_0001000010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000010100) (ps:=profiles) box_0001000010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt37 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw20,pw19,pw98] (by decide +kernel) (gx:=gap28Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_0001000010101 : RayRectangle := box_000100001010.half true true

private def box_00010000101010 : RayRectangle := box_0001000010101.half false false

private def box_000100001010100 : RayRectangle := box_00010000101010.half true false

private def pw217 := cornerPower qLo qHi (25/64:ℚ) (2254005459782,2254005459808) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (1632025/4194304:ℚ) (2240120666718,2240120666744) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (4187929/4194304:ℚ) (9975920574122,9975920574125) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (3938535/4194304:ℚ) (9050875479038,9050875479047) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (1894169/4194304:ℚ) (2836649493131,2836649493158) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw27,pw217,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (119/128:ℚ) (8908720203670,8908720203680) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (13369737/33554432:ℚ) (2325980916909,2325980916935) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (33292681/33554432:ℚ) (9876642839733,9876642839737) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (31456887/33554432:ℚ) (9027488099032,9027488099041) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (15729033/33554432:ℚ) (3009341458498,3009341458525) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw222,pw188,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (12935303/33554432:ℚ) (2207333052000,2207333052026) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (33382535/33554432:ℚ) (9918925231618,9918925231621) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (31367033/33554432:ℚ) (8986651979812,8986651979821) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (15294599/33554432:ℚ) (2878671429698,2878671429725) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw222,pw217,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower (2-qHi) (2-qLo) (128/119:ℚ) (10307215014260,10307215014271) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-119/128:ℚ) pw231.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-119/128:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw231 (B:=(119/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw232 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (-13/32:ℚ) (-25/64:ℚ) pw232.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-13/32:ℚ):ℝ) ((-25/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw232 (B:=(25/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100001010100 : Fin 3 → ℚ := ![(14075/131072:ℚ), (2464513/8388608:ℚ), (-76863/131072:ℚ)]

private def mixed_000100001010100 : ℚ := (39/512:ℚ)

private def form_000100001010100 : CornerBilinear := cornerBilinearOf 1 shift_000100001010100 mixed_000100001010100

private theorem check_000100001010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100001010100) (cross:=mixed_000100001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100001010100) (ps:=profiles) box_000100001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw197,pw20,pw19,pw98] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_000100001010101 : RayRectangle := box_00010000101010.half true true

private theorem check_000100001010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001010101 :=
  adaptiveCornerCheck_omitted (r:=box_000100001010101) (main:=1) ![⟨(8968120748267,8968120748277),
    (9629511313651,9629511313660),
    (9582488958570,9582488958580)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2182974299254,2182974299279),
    (5770253977045,5770253977105),
    (5634096291049,5634096291111)⟩,⟨(2812928961573,2812928961600),
    (6356868209652,6356868209708),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000101010 :=
  adaptiveCornerCheck_split box_00010000101010 true check_000100001010100 check_000100001010101

private def box_00010000101011 : RayRectangle := box_0001000010101.half false true

private def pw233 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (6250949/16777216:ℚ) (2091266513254,2091266513279) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (16736709/16777216:ℚ) (9961759612923,9961759612926) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (15638075/16777216:ℚ) (8945417759442,8945417759452) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (7430597/16777216:ℚ) (2750456655605,2750456655632) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw222,pw233,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (3095299/8388608:ℚ) (2059355753919,2059355753944) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (8338179/8388608:ℚ) (9904885982585,9904885982588) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (7783677/8388608:ℚ) (8881383921015,8881383921025) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (3750659/8388608:ℚ) (2792062483345,2792062483372) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw207,pw233,![pw238,pw239,pw240,pw241]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-119/128:ℚ) (-59/64:ℚ) pw216.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-119/128:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw242 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-13/32:ℚ) (-3/8:ℚ) pw242.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-13/32:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw242 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000101011 : Fin 3 → ℚ := ![(7153/65536:ℚ), (1242473/4194304:ℚ), (-304519/524288:ℚ)]

private def mixed_00010000101011 : ℚ := (41/512:ℚ)

private def form_00010000101011 : CornerBilinear := cornerBilinearOf 1 shift_00010000101011 mixed_00010000101011

private theorem check_00010000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000101011) (cross:=mixed_00010000101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000101011) (ps:=profiles) box_00010000101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt41 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw197,pw20,pw37,pw98] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_0001000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010101 :=
  adaptiveCornerCheck_split box_0001000010101 false check_00010000101010 check_00010000101011

private theorem check_000100001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001010 :=
  adaptiveCornerCheck_split box_000100001010 true check_0001000010100 check_0001000010101

private def box_000100001011 : RayRectangle := box_00010000101.half false true

private def pw243 := cornerPower qLo qHi (6069939/16777216:ℚ) (1996101770872,1996101770897) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (16555699/16777216:ℚ) (9791540025936,9791540025940) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (15425869/16777216:ℚ) (8753787709884,8753787709895) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (7642803/16777216:ℚ) (2875989157258,2875989157285) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw198,pw233,![pw243,pw244,pw245,pw246]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw117.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw117 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw242.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw242 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100001011 : Fin 3 → ℚ := ![(14181/131072:ℚ), (1232787/4194304:ℚ), (-616341/1048576:ℚ)]

private def mixed_000100001011 : ℚ := (157/2048:ℚ)

private def form_000100001011 : CornerBilinear := cornerBilinearOf 1 shift_000100001011 mixed_000100001011

private theorem check_000100001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100001011) (cross:=mixed_000100001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100001011) (ps:=profiles) box_000100001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt46 pt39 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw20,pw19,pw82] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_00010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000101 :=
  adaptiveCornerCheck_split box_00010000101 false check_000100001010 check_000100001011

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_split box_0001000010 true check_00010000100 check_00010000101

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def pw247 := cornerPower qLo qHi (11657603/33554432:ℚ) (1871885665011,1871885665035) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (32629123/33554432:ℚ) (9566463919805,9566463919811) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (30285437/33554432:ℚ) (8500485578477,8500485578489) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (15851907/33554432:ℚ) (3046686979925,3046686979953) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw7,pw233,![pw247,pw248,pw249,pw250]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw242.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw242 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000011 : Fin 3 → ℚ := ![(13981/131072:ℚ), (4862519/16777216:ℚ), (-157381/262144:ℚ)]

private def mixed_0001000011 : ℚ := (4637/65536:ℚ)

private def form_0001000011 : CornerBilinear := cornerBilinearOf 1 shift_0001000011 mixed_0001000011

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000011) (cross:=mixed_0001000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000011) (ps:=profiles) box_0001000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt47 pt19 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw20,pw19,pw56] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 false check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half true true

private def box_000100010 : RayRectangle := box_00010001.half false false

private def box_0001000100 : RayRectangle := box_000100010.half true false

private def box_00010001000 : RayRectangle := box_0001000100.half true false

private theorem check_00010001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001000 :=
  adaptiveCornerCheck_omitted (r:=box_00010001000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩,⟨(2254005459782,2254005459808),
    (6165745954114,6165745954171),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010001001 : RayRectangle := box_0001000100.half true true

private theorem check_00010001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001001 :=
  adaptiveCornerCheck_omitted (r:=box_00010001001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1709780940572,1709780940595),
    (5354505562457,5354505562521),
    (5064145854069,5064145854135)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000100 :=
  adaptiveCornerCheck_split box_0001000100 true check_00010001000 check_00010001001

private def box_0001000101 : RayRectangle := box_000100010.half true true

private def box_00010001010 : RayRectangle := box_0001000101.half false false

private theorem check_00010001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001010 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_00010001010) (main:=1) ![(31145/32768:ℚ), (1:ℚ), (14263/131072:ℚ)] ![(1:ℚ), (1:ℚ), (166257/1048576:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private def box_00010001011 : RayRectangle := box_0001000101.half false true

private theorem check_00010001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001011 :=
  adaptiveCornerCheck_omitted (r:=box_00010001011) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1709780940572,1709780940595),
    (5634096291049,5634096291111),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000101 :=
  adaptiveCornerCheck_split box_0001000101 false check_00010001010 check_00010001011

private theorem check_000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010 :=
  adaptiveCornerCheck_split box_000100010 true check_0001000100 check_0001000101

private def box_000100011 : RayRectangle := box_00010001.half false true

private def box_0001000110 : RayRectangle := box_000100011.half true false

private def box_00010001100 : RayRectangle := box_0001000110.half false false

private def box_000100011000 : RayRectangle := box_00010001100.half false false

private def box_0001000110000 : RayRectangle := box_000100011000.half true false

private def box_00010001100000 : RayRectangle := box_0001000110000.half false false

private theorem check_00010001100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100000 :=
  adaptiveCornerCheck_omitted (r:=box_00010001100000) (main:=1) ![⟨(8968120748267,8968120748277),
    (9629511313651,9629511313660),
    (9582488958570,9582488958580)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩,⟨(2583893202641,2583893202668),
    (6229915170488,6229915170545),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010001100001 : RayRectangle := box_0001000110000.half false true

private def box_000100011000010 : RayRectangle := box_00010001100001.half true false

private def box_0001000110000100 : RayRectangle := box_000100011000010.half false false

private theorem check_0001000110000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110000100 :=
  adaptiveCornerCheck_omitted (r:=box_0001000110000100) (main:=1) ![⟨(8879074596922,8879074596932),
    (9582488958570,9582488958580),
    (9558916295062,9558916295072)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2043448135087,2043448135112),
    (5634096291049,5634096291111),
    (5495562684031,5495562684094)⟩,⟨(2716625629092,2716625629119),
    (6261824470982,6261824471038),
    (6101099357565,6101099357622)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000110000101 : RayRectangle := box_000100011000010.half false true

private def pw251 := cornerPower qLo qHi (237/256:ℚ) (8849465476287,8849465476298) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (1555193/4194304:ℚ) (2075287703597,2075287703622) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (4176633/4194304:ℚ) (9933306361508,9933306361512) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (3900679/4194304:ℚ) (8913380975920,8913380975930) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (1866489/4194304:ℚ) (2771229869533,2771229869560) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw251,pw233,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (23/64:ℚ) (1974967839573,1974967839597) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (3002325/8388608:ℚ) (1962179346266,1962179346290) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (8376277/8388608:ℚ) (9976711549647,9976711549650) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (7778347/8388608:ℚ) (8871746628506,8871746628516) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (3624917/8388608:ℚ) (2645164031520,2645164031546) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw251,pw256,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (11949043/33554432:ℚ) (1946597846768,1946597846792) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (33444851/33554432:ℚ) (9948288260670,9948288260674) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (31042573/33554432:ℚ) (8839763806529,8839763806539) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (14570483/33554432:ℚ) (2665668962371,2665668962398) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw207,pw256,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (-237/256:ℚ) (-59/64:ℚ) pw216.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-237/256:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw216 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw266 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-23/64:ℚ) pw266.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-23/64:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw266 (B:=(23/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000110000101 : Fin 3 → ℚ := ![(1843/16384:ℚ), (1265009/4194304:ℚ), (-148533/262144:ℚ)]

private def mixed_0001000110000101 : ℚ := (91/1024:ℚ)

private def form_0001000110000101 : CornerBilinear := cornerBilinearOf 1 shift_0001000110000101 mixed_0001000110000101

private theorem check_0001000110000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000110000101) (cross:=mixed_0001000110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000110000101) (ps:=profiles) box_0001000110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt46 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw242,pw20,pw37,pw152] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_000100011000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011000010 :=
  adaptiveCornerCheck_split box_000100011000010 false check_0001000110000100 check_0001000110000101

private def box_000100011000011 : RayRectangle := box_00010001100001.half true true

private theorem check_000100011000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011000011 :=
  adaptiveCornerCheck_omitted (r:=box_000100011000011) (main:=1) ![⟨(8849465476287,8849465476298),
    (9582488958570,9582488958580),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1907352913248,1907352913272),
    (5495562684031,5495562684094),
    (5354505562457,5354505562521)⟩,⟨(2583893202641,2583893202668),
    (6165745954114,6165745954171),
    (5970324151001,5970324151060)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010001100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100001 :=
  adaptiveCornerCheck_split box_00010001100001 true check_000100011000010 check_000100011000011

private theorem check_0001000110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110000 :=
  adaptiveCornerCheck_split box_0001000110000 false check_00010001100000 check_00010001100001

private def box_0001000110001 : RayRectangle := box_000100011000.half true true

private theorem check_0001000110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110001 :=
  adaptiveCornerCheck_omitted (r:=box_0001000110001) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1709780940572,1709780940595),
    (5354505562457,5354505562521),
    (5064145854069,5064145854135)⟩,⟨(2325872551396,2325872551422),
    (6035963051015,6035963051073),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011000 :=
  adaptiveCornerCheck_split box_000100011000 true check_0001000110000 check_0001000110001

private def box_000100011001 : RayRectangle := box_00010001100.half false true

private def box_0001000110010 : RayRectangle := box_000100011001.half true false

private def pw267 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (11518021/33554432:ℚ) (1836486554398,1836486554422) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (33538117/33554432:ℚ) (9992294613852,9992294613855) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (30949307/33554432:ℚ) (8797706318394,8797706318404) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (14139461/33554432:ℚ) (2541771876261,2541771876288) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw207,pw267,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (11277469/33554432:ℚ) (1776068172386,1776068172410) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (33297565/33554432:ℚ) (9878939378916,9878939378920) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (30665571/33554432:ℚ) (8670213888638,8670213888650) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (14423197/33554432:ℚ) (2623087065636,2623087065662) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw198,pw267,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw276.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw276 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000110010 : Fin 3 → ℚ := ![(15009/131072:ℚ), (2552439/8388608:ℚ), (-293693/524288:ℚ)]

private def mixed_0001000110010 : ℚ := (383/4096:ℚ)

private def form_0001000110010 : CornerBilinear := cornerBilinearOf 1 shift_0001000110010 mixed_0001000110010

private theorem check_0001000110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000110010) (cross:=mixed_0001000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000110010) (ps:=profiles) box_0001000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt52 pt47 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw242,pw20,pw37,pw152] (by decide +kernel) (gx:=gap33Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_0001000110011 : RayRectangle := box_000100011001.half true true

private def box_00010001100110 : RayRectangle := box_0001000110011.half false false

private def box_000100011001100 : RayRectangle := box_00010001100110.half true false

private def box_0001000110011000 : RayRectangle := box_000100011001100.half false false

private theorem check_0001000110011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110011000 :=
  adaptiveCornerCheck_omitted (r:=box_0001000110011000) (main:=1) ![⟨(8760857350816,8760857350827),
    (9535302314482,9535302314493),
    (9511646768878,9511646768889)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1774751145532,1774751145556),
    (5354505562457,5354505562521),
    (5210760961746,5210760961811)⟩,⟨(2490594739198,2490594739224),
    (6068593209875,6068593209933),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000110011001 : RayRectangle := box_000100011001100.half false true

private def box_00010001100110010 : RayRectangle := box_0001000110011001.half true false

private def pw277 := cornerPower qLo qHi (235/256:ℚ) (8731394494868,8731394494879) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (5728935/16777216:ℚ) (1821308804738,1821308804762) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (16738983/16777216:ℚ) (9963904935988,9963904935991) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (15439193/16777216:ℚ) (8765774686972,8765774686983) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (7105191/16777216:ℚ) (2562008300472,2562008300499) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw277,pw267,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (43/128:ℚ) (1774751145532,1774751145556) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (11242849/33554432:ℚ) (1767434337008,1767434337032) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (33525089/33554432:ℚ) (9986143214135,9986143214138) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (30831263/33554432:ℚ) (8744581625277,8744581625288) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (13995361/33554432:ℚ) (2500837480550,2500837480576) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw277,pw282,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (117/128:ℚ) (8672578755516,8672578755527) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (11397727/33554432:ℚ) (1806179602560,1806179602584) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (33417823/33554432:ℚ) (9935548850475,9935548850478) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (30807457/33554432:ℚ) (8733882333284,8733882333295) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (14281311/33554432:ℚ) (2582306182583,2582306182609) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw287,pw267,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (11182759/33554432:ℚ) (1752485473823,1752485473847) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (33464999/33554432:ℚ) (9957788762321,9957788762324) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (30760281/33554432:ℚ) (8712693990293,8712693990304) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (14066343/33554432:ℚ) (2520970638377,2520970638404) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw287,pw282,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower (2-qHi) (2-qLo) (128/117:ℚ) (10379978839242,10379978839255) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (-235/256:ℚ) (-117/128:ℚ) pw296.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-235/256:ℚ):ℝ) ((-117/128:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw296 (B:=(117/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw297 := cornerPower (2-qHi) (2-qLo) (128/43:ℚ) (15726080458853,15726080459039) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (-11/32:ℚ) (-43/128:ℚ) pw297.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-11/32:ℚ):ℝ) ((-43/128:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(43/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010001100110010 : Fin 3 → ℚ := ![(7725/65536:ℚ), (5188577/16777216:ℚ), (-35747/65536:ℚ)]

private def mixed_00010001100110010 : ℚ := (53/512:ℚ)

private def form_00010001100110010 : CornerBilinear := cornerBilinearOf 1 shift_00010001100110010 mixed_00010001100110010

private theorem check_00010001100110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001100110010) (cross:=mixed_00010001100110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001100110010) (ps:=profiles) box_00010001100110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw276,pw20,pw37,pw182] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_00010001100110011 : RayRectangle := box_0001000110011001.half true true

private theorem check_00010001100110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100110011 :=
  adaptiveCornerCheck_omitted (r:=box_00010001100110011) (main:=1) ![⟨(8701968285631,8701968285642),
    (9511646768878,9511646768889),
    (9487949407744,9487949407756)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1742154261864,1742154261888),
    (5282980154145,5282980154210),
    (5210760961746,5210760961811)⟩,⟨(2490594739198,2490594739224),
    (6035963051015,6035963051073),
    (5937312042224,5937312042284)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000110011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110011001 :=
  adaptiveCornerCheck_split box_0001000110011001 true check_00010001100110010 check_00010001100110011

private theorem check_000100011001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011001100 :=
  adaptiveCornerCheck_split box_000100011001100 false check_0001000110011000 check_0001000110011001

private def box_000100011001101 : RayRectangle := box_00010001100110.half true true

private theorem check_000100011001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011001101 :=
  adaptiveCornerCheck_omitted (r:=box_000100011001101) (main:=1) ![⟨(8731394494868,8731394494879),
    (9535302314482,9535302314493),
    (9487949407744,9487949407756)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1645709407092,1645709407115),
    (5210760961746,5210760961811),
    (5064145854069,5064145854135)⟩,⟨(2362117425550,2362117425576),
    (5970324151001,5970324151060),
    (5770253977045,5770253977105)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010001100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100110 :=
  adaptiveCornerCheck_split box_00010001100110 true check_000100011001100 check_000100011001101

private def box_00010001100111 : RayRectangle := box_0001000110011.half false true

private def box_000100011001110 : RayRectangle := box_00010001100111.half true false

private def pw298 := cornerPower qLo qHi (21/64:ℚ) (1709780940572,1709780940595) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (342753/1048576:ℚ) (1699466672978,1699466673001) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (1047265/1048576:ℚ) (9980190984092,9980190984095) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (959775/1048576:ℚ) (8691387846462,8691387846473) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (432865/1048576:ℚ) (2460266844963,2460266844989) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw287,pw298,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (10848051/33554432:ℚ) (1670080037257,1670080037280) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (33392435/33554432:ℚ) (9923587928215,9923587928219) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (30570701/33554432:ℚ) (8627738894209,8627738894221) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (13993779/33554432:ℚ) (2500389444999,2500389445025) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw198,pw298,![pw303,pw304,pw305,pw306]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (-117/128:ℚ) (-29/32:ℚ) pw117.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-117/128:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw117 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw307 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (-11/32:ℚ) (-21/64:ℚ) pw307.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-11/32:ℚ):ℝ) ((-21/64:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw307 (B:=(21/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100011001110 : Fin 3 → ℚ := ![(3875/32768:ℚ), (5201137/16777216:ℚ), (-71283/131072:ℚ)]

private def mixed_000100011001110 : ℚ := (213/2048:ℚ)

private def form_000100011001110 : CornerBilinear := cornerBilinearOf 1 shift_000100011001110 mixed_000100011001110

private theorem check_000100011001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100011001110) (cross:=mixed_000100011001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100011001110) (ps:=profiles) box_000100011001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt58 pt53 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw276,pw20,pw37,pw182] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_000100011001111 : RayRectangle := box_00010001100111.half true true

private def box_0001000110011110 : RayRectangle := box_000100011001111.half false false

private theorem check_0001000110011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110011110 :=
  adaptiveCornerCheck_omitted (r:=box_0001000110011110) (main:=1) ![⟨(8643225937030,8643225937042),
    (9487949407744,9487949407756),
    (9464209977991,9464209978003)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1645709407092,1645709407115),
    (5210760961746,5210760961811),
    (5064145854069,5064145854135)⟩,⟨(2416871537305,2416871537331),
    (6003207252993,6003207253052),
    (5837484050566,5837484050626)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000110011111 : RayRectangle := box_000100011001111.half false true

private def pw308 := cornerPower qLo qHi (233/256:ℚ) (8613909862781,8613909862792) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (2727017/8388608:ℚ) (1684748361240,1684748361263) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (8363113/8388608:ℚ) (9951872010506,9951872010509) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (7660439/8388608:ℚ) (8659544251136,8659544251148) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (3480681/8388608:ℚ) (2480296649056,2480296649083) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw308,pw298,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (10479801/33554432:ℚ) (1581120377167,1581120377190) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (33548473/33554432:ℚ) (9997185378984,9997185378987) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (30545735/33554432:ℚ) (8616573969612,8616573969624) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (13494457/33554432:ℚ) (2360465118959,2360465118985) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw308,pw313,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (10419899/33554432:ℚ) (1566820082929,1566820082952) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (33488571/33554432:ℚ) (9968908050117,9968908050120) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (30474565/33554432:ℚ) (8584775673832,8584775673844) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (13565627/33554432:ℚ) (2380226943950,2380226943976) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw198,pw313,![pw318,pw319,pw320,pw321]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (-233/256:ℚ) (-29/32:ℚ) pw117.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-233/256:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw117 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw322 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (-21/64:ℚ) (-5/16:ℚ) pw322.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-21/64:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw322 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000110011111 : Fin 3 → ℚ := ![(3967/32768:ℚ), (5270411/16777216:ℚ), (-2177/4096:ℚ)]

private def mixed_0001000110011111 : ℚ := (115/1024:ℚ)

private def form_0001000110011111 : CornerBilinear := cornerBilinearOf 1 shift_0001000110011111 mixed_0001000110011111

private theorem check_0001000110011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000110011111) (cross:=mixed_0001000110011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000110011111) (ps:=profiles) box_0001000110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt59 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw276,pw20,pw37,pw182] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_000100011001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011001111 :=
  adaptiveCornerCheck_split box_000100011001111 false check_0001000110011110 check_0001000110011111

private theorem check_00010001100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100111 :=
  adaptiveCornerCheck_split box_00010001100111 true check_000100011001110 check_000100011001111

private theorem check_0001000110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110011 :=
  adaptiveCornerCheck_split box_0001000110011 false check_00010001100110 check_00010001100111

private theorem check_000100011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011001 :=
  adaptiveCornerCheck_split box_000100011001 true check_0001000110010 check_0001000110011

private theorem check_00010001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001100 :=
  adaptiveCornerCheck_split box_00010001100 false check_000100011000 check_000100011001

private def box_00010001101 : RayRectangle := box_0001000110.half false true

private def pw323 := cornerPower qLo qHi (2485269/8388608:ℚ) (1454246953977,1454246953999) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (8252437/8388608:ℚ) (9743939739461,9743939739466) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (7476203/8388608:ℚ) (8331782100148,8331782100161) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (3533845/8388608:ℚ) (2540609216514,2540609216540) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw7,pw313,![pw323,pw324,pw325,pw326]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw322.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw322 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010001101 : Fin 3 → ℚ := ![(62725/524288:ℚ), (5211893/16777216:ℚ), (-571295/1048576:ℚ)]

private def mixed_00010001101 : ℚ := (863/8192:ℚ)

private def form_00010001101 : CornerBilinear := cornerBilinearOf 1 shift_00010001101 mixed_00010001101

private theorem check_00010001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001101) (cross:=mixed_00010001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001101) (ps:=profiles) box_00010001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt62 pt48 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw242,pw20,pw37,pw98] (by decide +kernel) (gx:=gap35Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_0001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110 :=
  adaptiveCornerCheck_split box_0001000110 false check_00010001100 check_00010001101

private def box_0001000111 : RayRectangle := box_000100011.half true true

private def box_00010001110 : RayRectangle := box_0001000111.half false false

private def box_000100011100 : RayRectangle := box_00010001110.half true false

private theorem check_000100011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011100 :=
  adaptiveCornerCheck_omitted (r:=box_000100011100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1458978784957,1458978784979),
    (5064145854069,5064145854135),
    (4761456152524,4761456152591)⟩,⟨(2112786109142,2112786109167),
    (5904169184603,5904169184663),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100011101 : RayRectangle := box_00010001110.half true true

private theorem check_000100011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011101 :=
  adaptiveCornerCheck_omitted (r:=box_000100011101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001110 :=
  adaptiveCornerCheck_split box_00010001110 true check_000100011100 check_000100011101

private def box_00010001111 : RayRectangle := box_0001000111.half false true

private def box_000100011110 : RayRectangle := box_00010001111.half true false

private def box_0001000111100 : RayRectangle := box_000100011110.half false false

private def box_00010001111000 : RayRectangle := box_0001000111100.half false false

private def box_000100011110000 : RayRectangle := box_00010001111000.half true false

private def box_0001000111100000 : RayRectangle := box_000100011110000.half false false

private def box_00010001111000000 : RayRectangle := box_0001000111100000.half true false

private def pw327 := cornerPower qLo qHi (39/128:ℚ) (1520298809160,1520298809182) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (2551579/8388608:ℚ) (1516223369437,1516223369460) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (8384283/8388608:ℚ) (9991829479895,9991829479898) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (7606501/8388608:ℚ) (8563103845744,8563103845756) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (3338011/8388608:ℚ) (2321104109654,2321104109680) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw198,pw327,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (231/256:ℚ) (8497013663742,8497013663754) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (10360007/33554432:ℚ) (1552570172925,1552570172947) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (33428679/33554432:ℚ) (9940665006673,9940665006677) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (30403385/33554432:ℚ) (8553016329788,8553016329800) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (13636807/33554432:ℚ) (2400052299195,2400052299221) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw332,pw313,![pw333,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (5073243/16777216:ℚ) (1502160099633,1502160099656) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (16738651/16777216:ℚ) (9963591711965,9963591711969) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (15177381/16777216:ℚ) (8531346531487,8531346531499) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (6711643/16777216:ℚ) (2340763891085,2340763891111) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw332,pw327,![pw337,pw338,pw339,pw340]⟩

private def pw341 := cornerPower (2-qHi) (2-qLo) (256/231:ℚ) (10435716861884,10435716861898) (by decide +kernel)

private def gap47Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-231/256:ℚ) pw341.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-231/256:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw341 (B:=(231/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw342 := cornerPower (2-qHi) (2-qLo) (128/39:ℚ) (16376446870018,16376446870228) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-39/128:ℚ) pw342.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-39/128:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw342 (B:=(39/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010001111000000 : Fin 3 → ℚ := ![(2031/16384:ℚ), (5334211/16777216:ℚ), (-68127/131072:ℚ)]

private def mixed_00010001111000000 : ℚ := (31/256:ℚ)

private def form_00010001111000000 : CornerBilinear := cornerBilinearOf 1 shift_00010001111000000 mixed_00010001111000000

private theorem check_00010001111000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001111000000) (cross:=mixed_00010001111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001111000000) (ps:=profiles) box_00010001111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw322,pw20,pw37,pw182] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_00010001111000001 : RayRectangle := box_0001000111100000.half true true

private theorem check_00010001111000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111000001 :=
  adaptiveCornerCheck_omitted (r:=box_00010001111000001) (main:=1) ![⟨(8526182432997,8526182433010),
    (9440428223900,9440428223913),
    (9416603887090,9416603887104)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1489522334540,1489522334562),
    (4989698655708,4989698655774),
    (4914454854596,4914454854663)⟩,⟨(2307827787441,2307827787467),
    (5870893795543,5870893795603),
    (5770253977045,5770253977105)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000111100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111100000 :=
  adaptiveCornerCheck_split box_0001000111100000 true check_00010001111000000 check_00010001111000001

private def box_0001000111100001 : RayRectangle := box_000100011110000.half false true

private def pw343 := cornerPower qLo qHi (19/64:ℚ) (1458978784957,1458978784979) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (9933307/33554432:ℚ) (1452446054008,1452446054030) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (33526267/33554432:ℚ) (9986699370096,9986699370099) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (30305797/33554432:ℚ) (8509544824060,8509544824072) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (13210107/33554432:ℚ) (2282118253506,2282118253531) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw332,pw343,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (115/128:ℚ) (8438786884725,8438786884738) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (5150063/16777216:ℚ) (1538370974766,1538370974788) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (16684399/16777216:ℚ) (9912456726636,9912456726640) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (15166097/16777216:ℚ) (8521295552687,8521295552699) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (6853999/16777216:ℚ) (2419941358250,2419941358276) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw348,pw313,![pw349,pw350,pw351,pw352]⟩

private def pw353 := cornerPower qLo qHi (617097/2097152:ℚ) (1438622046476,1438622046498) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (2091657/2097152:ℚ) (9958502330961,9958502330964) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (1889655/2097152:ℚ) (8477827717507,8477827717519) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (830089/2097152:ℚ) (2301676439450,2301676439476) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw348,pw343,![pw353,pw354,pw355,pw356]⟩

private def pw357 := cornerPower (2-qHi) (2-qLo) (128/115:ℚ) (10454524334166,10454524334181) (by decide +kernel)

private def gap49Cap : ℚ := cornerBlendUpper qHi (-231/256:ℚ) (-115/128:ℚ) pw357.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-231/256:ℚ):ℝ) ((-115/128:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw357 (B:=(115/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw358 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def gap50Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-19/64:ℚ) pw358.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-19/64:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw358 (B:=(19/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000111100001 : Fin 3 → ℚ := ![(8175/65536:ℚ), (41819/131072:ℚ), (-67725/131072:ℚ)]

private def mixed_0001000111100001 : ℚ := (63/512:ℚ)

private def form_0001000111100001 : CornerBilinear := cornerBilinearOf 1 shift_0001000111100001 mixed_0001000111100001

private theorem check_0001000111100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000111100001) (cross:=mixed_0001000111100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000111100001) (ps:=profiles) box_0001000111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw322,pw20,pw117,pw182] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private theorem check_000100011110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011110000 :=
  adaptiveCornerCheck_split box_000100011110000 false check_0001000111100000 check_0001000111100001

private def box_000100011110001 : RayRectangle := box_00010001111000.half true true

private theorem check_000100011110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011110001 :=
  adaptiveCornerCheck_omitted (r:=box_000100011110001) (main:=1) ![⟨(8497013663742,8497013663754),
    (9440428223900,9440428223913),
    (9392736706477,9392736706490)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1398595553510,1398595553531),
    (4914454854596,4914454854663),
    (4761456152524,4761456152591)⟩,⟨(2218384952891,2218384952916),
    (5837484050566,5837484050626),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010001111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111000 :=
  adaptiveCornerCheck_split box_00010001111000 true check_000100011110000 check_000100011110001

private def box_00010001111001 : RayRectangle := box_0001000111100.half false true

private def box_000100011110010 : RayRectangle := box_00010001111001.half true false

private def pw359 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (10180397/33554432:ℚ) (1510125072041,1510125072064) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (33249069/33554432:ℚ) (9856144479659,9856144479663) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (30189779/33554432:ℚ) (8457969949448,8457969949461) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (13850413/33554432:ℚ) (2459910177288,2459910177314) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw359,pw313,![pw360,pw361,pw362,pw363]⟩

private def pw364 := cornerPower qLo qHi (4877039/16777216:ℚ) (1411128970021,1411128970043) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (16673519/16777216:ℚ) (9902213523719,9902213523723) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (15045905/16777216:ℚ) (8414508792173,8414508792186) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (6712047/16777216:ℚ) (2340987215787,2340987215813) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw359,pw343,![pw364,pw365,pw366,pw367]⟩

private def pw368 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (-115/128:ℚ) (-57/64:ℚ) pw368.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((-115/128:ℚ):ℝ) ((-57/64:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw368 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100011110010 : Fin 3 → ℚ := ![(16443/131072:ℚ), (5363527/16777216:ℚ), (-135105/262144:ℚ)]

private def mixed_000100011110010 : ℚ := (255/2048:ℚ)

private def form_000100011110010 : CornerBilinear := cornerBilinearOf 1 shift_000100011110010 mixed_000100011110010

private theorem check_000100011110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100011110010) (cross:=mixed_000100011110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100011110010) (ps:=profiles) box_000100011110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw322,pw20,pw117,pw182] (by decide +kernel) (gx:=gap51Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_000100011110011 : RayRectangle := box_00010001111001.half true true

private def box_0001000111100110 : RayRectangle := box_000100011110011.half false false

private def box_00010001111001100 : RayRectangle := box_0001000111100110.half true false

private def pw369 := cornerPower qLo qHi (37/128:ℚ) (1398595553510,1398595553531) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (4830395/16777216:ℚ) (1389798172662,1389798172683) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (16757947/16777216:ℚ) (9981802474528,9981802474531) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (15092549/16777216:ℚ) (8455891477629,8455891477642) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (6534331/16777216:ℚ) (2243510532992,2243510533018) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw348,pw369,![pw370,pw371,pw372,pw373]⟩

private def pw374 := cornerPower qLo qHi (229/256:ℚ) (8380708006932,8380708006945) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (9813809/33554432:ℚ) (1424849653913,1424849653935) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (33406769/33554432:ℚ) (9930340380805,9930340380808) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (30163151/33554432:ℚ) (8446149018545,8446149018558) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (13352753/33554432:ℚ) (2321299462093,2321299462119) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw374,pw343,![pw375,pw376,pw377,pw378]⟩

private def pw379 := cornerPower qLo qHi (4800557/16777216:ℚ) (1376215921088,1376215921109) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (16728109/16777216:ℚ) (9953647795707,9953647795711) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (15056851/16777216:ℚ) (8424213384128,8424213384141) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (6570029/16777216:ℚ) (2262967839847,2262967839872) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw374,pw369,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower (2-qHi) (2-qLo) (256/229:ℚ) (10473447873655,10473447873670) (by decide +kernel)

private def gap52Cap : ℚ := cornerBlendUpper qHi (-115/128:ℚ) (-229/256:ℚ) pw383.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-115/128:ℚ):ℝ) ((-229/256:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw383 (B:=(229/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw384 := cornerPower (2-qHi) (2-qLo) (128/37:ℚ) (16738195433696,16738195433920) (by decide +kernel)

private def gap53Cap : ℚ := cornerBlendUpper qHi (-19/64:ℚ) (-37/128:ℚ) pw384.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((-19/64:ℚ):ℝ) ((-37/128:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw384 (B:=(37/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010001111001100 : Fin 3 → ℚ := ![(8339/65536:ℚ), (2705251/8388608:ℚ), (-8285/16384:ℚ)]

private def mixed_00010001111001100 : ℚ := (67/512:ℚ)

private def form_00010001111001100 : CornerBilinear := cornerBilinearOf 1 shift_00010001111001100 mixed_00010001111001100

private theorem check_00010001111001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001111001100) (cross:=mixed_00010001111001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001111001100) (ps:=profiles) box_00010001111001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw322,pw20,pw117,pw197] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_00010001111001101 : RayRectangle := box_0001000111100110.half true true

private theorem check_00010001111001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111001101 :=
  adaptiveCornerCheck_omitted (r:=box_00010001111001101) (main:=1) ![⟨(8409728941482,8409728941495),
    (9392736706477,9392736706490),
    (9368826418230,9368826418244)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1368758478269,1368758478290),
    (4838384617552,4838384617619),
    (4761456152524,4761456152591)⟩,⟨(2236169029568,2236169029593),
    (5803938081906,5803938081967),
    (5702463475604,5702463475665)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000111100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111100110 :=
  adaptiveCornerCheck_split box_0001000111100110 true check_00010001111001100 check_00010001111001101

private def box_0001000111100111 : RayRectangle := box_000100011110011.half false true

private def pw385 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (586799/2097152:ℚ) (1328290236238,1328290236259) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (2094127/2097152:ℚ) (9977147634357,9977147634360) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (1878993/2097152:ℚ) (8402137129304,8402137129317) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (807983/2097152:ℚ) (2205284634437,2205284634462) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw374,pw385,![pw386,pw387,pw388,pw389]⟩

private def pw390 := cornerPower qLo qHi (9329191/33554432:ℚ) (1314952253050,1314952253071) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (33446439/33554432:ℚ) (9949036937885,9949036937889) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (29992409/33554432:ℚ) (8370496881996,8370496882009) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (12999207/33554432:ℚ) (2224641771637,2224641771663) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw359,pw385,![pw390,pw391,pw392,pw393]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (-229/256:ℚ) (-57/64:ℚ) pw368.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-229/256:ℚ):ℝ) ((-57/64:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw368 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw394 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def gap55Cap : ℚ := cornerBlendUpper qHi (-19/64:ℚ) (-9/32:ℚ) pw394.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((-19/64:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw394 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000111100111 : Fin 3 → ℚ := ![(8427/65536:ℚ), (5437589/16777216:ℚ), (-131279/262144:ℚ)]

private def mixed_0001000111100111 : ℚ := (69/512:ℚ)

private def form_0001000111100111 : CornerBilinear := cornerBilinearOf 1 shift_0001000111100111 mixed_0001000111100111

private theorem check_0001000111100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000111100111) (cross:=mixed_0001000111100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000111100111) (ps:=profiles) box_0001000111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt75 pt71 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw322,pw20,pw117,pw197] (by decide +kernel) (gx:=gap54Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_000100011110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011110011 :=
  adaptiveCornerCheck_split box_000100011110011 false check_0001000111100110 check_0001000111100111

private theorem check_00010001111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111001 :=
  adaptiveCornerCheck_split box_00010001111001 true check_000100011110010 check_000100011110011

private theorem check_0001000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111100 :=
  adaptiveCornerCheck_split box_0001000111100 false check_00010001111000 check_00010001111001

private def box_0001000111101 : RayRectangle := box_000100011110.half false true

private def pw395 := cornerPower qLo qHi (2272739/8388608:ℚ) (1262129259946,1262129259966) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (8302051/8388608:ℚ) (9836951522516,9836951522520) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (7426589/8388608:ℚ) (8244316858872,8244316858886) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (3321315/8388608:ℚ) (2302730180515,2302730180540) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw7,pw385,![pw395,pw396,pw397,pw398]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap57Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw394.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw394 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000111101 : Fin 3 → ℚ := ![(33683/262144:ℚ), (1355819/4194304:ℚ), (-33127/65536:ℚ)]

private def mixed_0001000111101 : ℚ := (543/4096:ℚ)

private def form_0001000111101 : CornerBilinear := cornerBilinearOf 1 shift_0001000111101 mixed_0001000111101

private theorem check_0001000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000111101) (cross:=mixed_0001000111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000111101) (ps:=profiles) box_0001000111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt76 pt63 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw322,pw20,pw117,pw182] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private theorem check_000100011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011110 :=
  adaptiveCornerCheck_split box_000100011110 false check_0001000111100 check_0001000111101

private def box_000100011111 : RayRectangle := box_00010001111.half true true

private def box_0001000111110 : RayRectangle := box_000100011111.half false false

private def box_00010001111100 : RayRectangle := box_0001000111110.half true false

private theorem check_00010001111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111100 :=
  adaptiveCornerCheck_omitted (r:=box_00010001111100) (main:=1) ![⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1280681587941,1280681587962),
    (4761456152524,4761456152591),
    (4604886430369,4604886430437)⟩,⟨(2112786109142,2112786109167),
    (5770253977045,5770253977105),
    (5495562684031,5495562684094)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010001111101 : RayRectangle := box_0001000111110.half true true

private theorem check_00010001111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111101 :=
  adaptiveCornerCheck_omitted (r:=box_00010001111101) (main:=1) ![⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1166645387911,1166645387931),
    (4604886430369,4604886430437),
    (4444444444440,4444444444509)⟩,⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111110 :=
  adaptiveCornerCheck_split box_0001000111110 true check_00010001111100 check_00010001111101

private def box_0001000111111 : RayRectangle := box_000100011111.half false true

private def box_00010001111110 : RayRectangle := box_0001000111111.half false false

private def box_000100011111100 : RayRectangle := box_00010001111110.half true false

private def pw399 := cornerPower qLo qHi (17/64:ℚ) (1223172958066,1223172958086) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (8905815/33554432:ℚ) (1221633096499,1221633096519) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (33547351/33554432:ℚ) (9996655456205,9996655456208) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (29891497/33554432:ℚ) (8325903141228,8325903141241) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (12575831/33554432:ℚ) (2110901954841,2110901954866) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw359,pw399,![pw400,pw401,pw402,pw403]⟩

private def pw404 := cornerPower qLo qHi (113/128:ℚ) (8207361466354,8207361466368) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (4605023/16777216:ℚ) (1288434748744,1288434748764) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (16663647/16777216:ℚ) (9892922706068,9892922706072) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (14924705/16777216:ℚ) (8307330582895,8307330582908) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (6571103/16777216:ℚ) (2263554187420,2263554187445) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw404,pw385,![pw405,pw406,pw407,pw408]⟩

private def pw409 := cornerPower qLo qHi (8786971/33554432:ℚ) (1195895864549,1195895864569) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (33428507/33554432:ℚ) (9940583939878,9940583939881) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (29748197/33554432:ℚ) (8262729037485,8262729037499) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (12719131/33554432:ℚ) (2149152646339,2149152646364) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw404,pw399,![pw409,pw410,pw411,pw412]⟩

private def pw413 := cornerPower (2-qHi) (2-qLo) (128/113:ℚ) (10530927266406,10530927266423) (by decide +kernel)

private def gap58Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-113/128:ℚ) pw413.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-113/128:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw413 (B:=(113/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw414 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private def gap59Cap : ℚ := cornerBlendUpper qHi (-9/32:ℚ) (-17/64:ℚ) pw414.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-9/32:ℚ):ℝ) ((-17/64:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw414 (B:=(17/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100011111100 : Fin 3 → ℚ := ![(17345/131072:ℚ), (5520761/16777216:ℚ), (-63459/131072:ℚ)]

private def mixed_000100011111100 : ℚ := (301/2048:ℚ)

private def form_000100011111100 : CornerBilinear := cornerBilinearOf 1 shift_000100011111100 mixed_000100011111100

private theorem check_000100011111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100011111100) (cross:=mixed_000100011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100011111100) (ps:=profiles) box_000100011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw394,pw20,pw117,pw197] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_000100011111101 : RayRectangle := box_00010001111110.half true true

private theorem check_000100011111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011111101 :=
  adaptiveCornerCheck_omitted (r:=box_000100011111101) (main:=1) ![⟨(8264995027534,8264995027548),
    (9344872755736,9344872755750),
    (9296834227374,9296834227390)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1166645387911,1166645387931),
    (4604886430369,4604886430437),
    (4444444444440,4444444444509)⟩,⟨(2078010383913,2078010383938),
    (5702463475604,5702463475665),
    (5495562684031,5495562684094)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010001111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111110 :=
  adaptiveCornerCheck_split box_00010001111110 true check_000100011111100 check_000100011111101

private def box_00010001111111 : RayRectangle := box_0001000111111.half false true

private def pw415 := cornerPower qLo qHi (8365515/33554432:ℚ) (1106266967815,1106266967834) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (33531339/33554432:ℚ) (9989094087272,9989094087275) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (29645365/33554432:ℚ) (8217504866201,8217504866215) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (12297675/33554432:ℚ) (2037380953709,2037380953734) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw404,pw116,![pw415,pw416,pw417,pw418]⟩

private def pw419 := cornerPower qLo qHi (8247063/33554432:ℚ) (1081542737977,1081542737996) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (33412887/33554432:ℚ) (9933222960920,9933222960924) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (29501673/33554432:ℚ) (8154464574527,8154464574541) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (12441367/33554432:ℚ) (2075240909133,2075240909158) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw7,pw116,![pw419,pw420,pw421,pw422]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (-113/128:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-113/128:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw423 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap61Cap : ℚ := cornerBlendUpper qHi (-9/32:ℚ) (-1/4:ℚ) pw423.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((-9/32:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw423 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010001111111 : Fin 3 → ℚ := ![(4431/32768:ℚ), (5578159/16777216:ℚ), (-248149/524288:ℚ)]

private def mixed_00010001111111 : ℚ := (319/2048:ℚ)

private def form_00010001111111 : CornerBilinear := cornerBilinearOf 1 shift_00010001111111 mixed_00010001111111

private theorem check_00010001111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001111111) (cross:=mixed_00010001111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001111111) (ps:=profiles) box_00010001111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt77 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw394,pw20,pw117,pw197] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private theorem check_0001000111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111111 :=
  adaptiveCornerCheck_split box_0001000111111 false check_00010001111110 check_00010001111111

private theorem check_000100011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011111 :=
  adaptiveCornerCheck_split box_000100011111 false check_0001000111110 check_0001000111111

private theorem check_00010001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001111 :=
  adaptiveCornerCheck_split box_00010001111 true check_000100011110 check_000100011111

private theorem check_0001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111 :=
  adaptiveCornerCheck_split box_0001000111 false check_00010001110 check_00010001111

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_split box_000100011 true check_0001000110 check_0001000111

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 false check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def box_00010010 : RayRectangle := box_0001001.half true false

private def pw424 := cornerPower qLo qHi (2433529/8388608:ℚ) (1406554472267,1406554472288) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (7676409/8388608:ℚ) (8688174817381,8688174817392) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (7003655/8388608:ℚ) (7512667480651,7512667480669) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (4530681/8388608:ℚ) (3766870274337,3766870274365) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw3,pw233,![pw424,pw425,pw426,pw427]⟩

private def shift_00010010 : Fin 3 → ℚ := ![(238375/2097152:ℚ), (620659/2097152:ℚ), (-618947/1048576:ℚ)]

private def mixed_00010010 : ℚ := (10785/131072:ℚ)

private def form_00010010 : CornerBilinear := cornerBilinearOf 1 shift_00010010 mixed_00010010

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010010) (cross:=mixed_00010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010010) (ps:=profiles) box_00010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt48 pt21 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw20,pw37,pw72] (by decide +kernel) (gx:=gap15Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_00010011 : RayRectangle := box_0001001.half true true

private def pw428 := cornerPower qLo qHi (6362663/33554432:ℚ) (716937324451,716937324466) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (31528487/33554432:ℚ) (9060077181257,9060077181266) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (27191769/33554432:ℚ) (7165940923561,7165940923580) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (14751271/33554432:ℚ) (2718281760639,2718281760666) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw3,pw116,![pw428,pw429,pw430,pw431]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw423.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw423 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010011 : Fin 3 → ℚ := ![(145463/1048576:ℚ), (5559617/16777216:ℚ), (-1039779/2097152:ℚ)]

private def mixed_00010011 : ℚ := (39087/262144:ℚ)

private def form_00010011 : CornerBilinear := cornerBilinearOf 1 shift_00010011 mixed_00010011

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010011) (cross:=mixed_00010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010011) (ps:=profiles) box_00010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt82 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw242,pw20,pw117,pw71] (by decide +kernel) (gx:=gap15Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_split box_0001001 true check_00010010 check_00010011

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half false true

private def pw432 := cornerPower qLo qHi (674727/8388608:ℚ) (184145272952,184145272960) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (6966183/8388608:ℚ) (7449059057038,7449059057056) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (5616729/8388608:ℚ) (5295285018990,5295285019016) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (4869031/8388608:ℚ) (4222374912081,4222374912109) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw88,pw116,![pw432,pw433,pw434,pw435]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw423.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw423 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101 : Fin 3 → ℚ := ![(739293/4194304:ℚ), (5938927/16777216:ℚ), (-2015383/4194304:ℚ)]

private def mixed_000101 : ℚ := (26093/131072:ℚ)

private def form_000101 : CornerBilinear := cornerBilinearOf 1 shift_000101 mixed_000101

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101) (cross:=mixed_000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101) (ps:=profiles) box_000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt84 pt23 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw197,pw19,pw16,pw39] (by decide +kernel) (gx:=gap14Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 false check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def box_0001100 : RayRectangle := box_000110.half true false

private def box_00011000 : RayRectangle := box_0001100.half false false

private def box_000110000 : RayRectangle := box_00011000.half false false

private def box_0001100000 : RayRectangle := box_000110000.half true false

private def box_00011000000 : RayRectangle := box_0001100000.half false false

private theorem check_00011000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011000000 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_00011000000) (main:=1) ![(31145/32768:ℚ), (1:ℚ), (72011/1048576:ℚ)] ![(1:ℚ), (1:ℚ), (29193/262144:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private def box_00011000001 : RayRectangle := box_0001100000.half false true

private theorem check_00011000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011000001 :=
  adaptiveCornerCheck_omitted (r:=box_00011000001) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1223172958066,1223172958086),
    (5064145854069,5064145854135),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100000 :=
  adaptiveCornerCheck_split box_0001100000 false check_00011000000 check_00011000001

private def box_0001100001 : RayRectangle := box_000110000.half true true

private theorem check_0001100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0001100001) (main:=1) ![(945701/1048576:ℚ), (1:ℚ), (4705/131072:ℚ)] ![(1:ℚ), (1:ℚ), (74049/1048576:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_000110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110000 :=
  adaptiveCornerCheck_split box_000110000 true check_0001100000 check_0001100001

private def box_000110001 : RayRectangle := box_00011000.half false true

private def box_0001100010 : RayRectangle := box_000110001.half true false

private def box_00011000100 : RayRectangle := box_0001100010.half false false

private theorem check_00011000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011000100 :=
  adaptiveCornerCheck_omitted (r:=box_00011000100) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011000101 : RayRectangle := box_0001100010.half false true

private def box_000110001010 : RayRectangle := box_00011000101.half true false

private def box_0001100010100 : RayRectangle := box_000110001010.half false false

private theorem check_0001100010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100010100 :=
  adaptiveCornerCheck_omitted (r:=box_0001100010100) (main:=1) ![⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩,⟨(1774751145532,1774751145556),
    (5495562684031,5495562684094),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001100010101 : RayRectangle := box_000110001010.half false true

private def box_00011000101010 : RayRectangle := box_0001100010101.half true false

private theorem check_00011000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011000101010 :=
  adaptiveCornerCheck_omitted (r:=box_00011000101010) (main:=1) ![⟨(8207361466354,8207361466368),
    (9344872755736,9344872755750),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1056582897622,1056582897641),
    (4444444444440,4444444444509),
    (4279782806063,4279782806133)⟩,⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011000101011 : RayRectangle := box_0001100010101.half true true

private theorem check_00011000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011000101011 :=
  adaptiveCornerCheck_omitted (r:=box_00011000101011) (main:=1) ![⟨(8207361466354,8207361466368),
    (9344872755736,9344872755750),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(950598675321,950598675339),
    (4279782806063,4279782806133),
    (4110497302741,4110497302810)⟩,⟨(1840611287094,1840611287117),
    (5495562684031,5495562684094),
    (5210760961746,5210760961811)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001100010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100010101 :=
  adaptiveCornerCheck_split box_0001100010101 true check_00011000101010 check_00011000101011

private theorem check_000110001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110001010 :=
  adaptiveCornerCheck_split box_000110001010 false check_0001100010100 check_0001100010101

private def box_000110001011 : RayRectangle := box_00011000101.half true true

private theorem check_000110001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110001011 :=
  adaptiveCornerCheck_omitted (r:=box_000110001011) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(1582545579396,1582545579418),
    (5354505562457,5354505562521),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011000101 :=
  adaptiveCornerCheck_split box_00011000101 true check_000110001010 check_000110001011

private theorem check_0001100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100010 :=
  adaptiveCornerCheck_split box_0001100010 false check_00011000100 check_00011000101

private def box_0001100011 : RayRectangle := box_000110001.half true true

private theorem check_0001100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100011 :=
  adaptiveCornerCheck_omitted (r:=box_0001100011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110001 :=
  adaptiveCornerCheck_split box_000110001 true check_0001100010 check_0001100011

private theorem check_00011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011000 :=
  adaptiveCornerCheck_split box_00011000 false check_000110000 check_000110001

private def box_00011001 : RayRectangle := box_0001100.half false true

private def box_000110010 : RayRectangle := box_00011001.half false false

private def box_0001100100 : RayRectangle := box_000110010.half true false

private def box_00011001000 : RayRectangle := box_0001100100.half false false

private def box_000110010000 : RayRectangle := box_00011001000.half true false

private def box_0001100100000 : RayRectangle := box_000110010000.half false false

private def box_00011001000000 : RayRectangle := box_0001100100000.half true false

private def pw436 := cornerPower qLo qHi (15/64:ℚ) (1003074095170,1003074095188) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (3913841/16777216:ℚ) (995677530959,995677530977) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (16758897/16777216:ℚ) (9982699361997,9982699362001) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (14698383/16777216:ℚ) (8108553218804,8108553218818) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (6010993/16777216:ℚ) (1965465582992,1965465583017) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw7,pw436,![pw437,pw438,pw439,pw440]⟩

private def pw441 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (8010371/33554432:ℚ) (1032759431908,1032759431926) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (33176195/33554432:ℚ) (9821927584911,9821927584915) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (29214077/33554432:ℚ) (8028830076173,8028830076188) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (12728963/33554432:ℚ) (2151786361794,2151786361819) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw441,pw116,![pw442,pw443,pw444,pw445]⟩

private def pw446 := cornerPower qLo qHi (7591731/33554432:ℚ) (948529429297,948529429315) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (33281843/33554432:ℚ) (9871547333194,9871547333198) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (29108429/33554432:ℚ) (7982859437580,7982859437595) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (12310323/33554432:ℚ) (2040703114760,2040703114784) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw441,pw436,![pw446,pw447,pw448,pw449]⟩

private def pw450 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def gap64Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-55/64:ℚ) pw450.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-55/64:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw450 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw451 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-15/64:ℚ) pw451.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-15/64:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw451 (B:=(15/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011001000000 : Fin 3 → ℚ := ![(9327/65536:ℚ), (5723367/16777216:ℚ), (-115741/262144:ℚ)]

private def mixed_00011001000000 : ℚ := (741/4096:ℚ)

private def form_00011001000000 : CornerBilinear := cornerBilinearOf 1 shift_00011001000000 mixed_00011001000000

private theorem check_00011001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011001000000) (cross:=mixed_00011001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011001000000) (ps:=profiles) box_00011001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt86 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw423,pw20,pw117,pw197] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_00011001000001 : RayRectangle := box_0001100100000.half true true

private def box_000110010000010 : RayRectangle := box_00011001000001.half false false

private theorem check_000110010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110010000010 :=
  adaptiveCornerCheck_omitted (r:=box_000110010000010) (main:=1) ![⟨(8035355775031,8035355775046),
    (9248618931175,9248618931191),
    (9200224629603,9200224629620)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(950598675321,950598675339),
    (4279782806063,4279782806133),
    (4110497302741,4110497302810)⟩,⟨(1941051715357,1941051715381),
    (5565135346622,5565135346685),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000110010000011 : RayRectangle := box_00011001000001.half false true

private def pw452 := cornerPower qLo qHi (111/128:ℚ) (7978319795984,7978319795999) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (7709667/33554432:ℚ) (971990076700,971990076719) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (33399779/33554432:ℚ) (9927047323802,9927047323805) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (29252637/33554432:ℚ) (8045632955555,8045632955570) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (12166115/33554432:ℚ) (2002943657617,2002943657642) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw452,pw436,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (911567/4194304:ℚ) (889966851921,889966851939) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (4188367/4194304:ℚ) (9977574286812,9977574286815) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (3643185/4194304:ℚ) (7998970354756,7998970354771) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (1468623/4194304:ℚ) (1895195459364,1895195459388) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw452,pw457,![pw458,pw459,pw460,pw461]⟩

private def pw462 := cornerPower qLo qHi (7175007/33554432:ℚ) (867341117587,867341117604) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (33389407/33554432:ℚ) (9922161716575,9922161716579) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (29000865/33554432:ℚ) (7936155255573,7936155255589) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (11893599/33554432:ℚ) (1932301453383,1932301453407) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw441,pw457,![pw462,pw463,pw464,pw465]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (-111/128:ℚ) (-55/64:ℚ) pw450.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((-111/128:ℚ):ℝ) ((-55/64:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw450 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw466 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def gap67Cap : ℚ := cornerBlendUpper qHi (-15/64:ℚ) (-7/32:ℚ) pw466.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((-15/64:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw466 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000110010000011 : Fin 3 → ℚ := ![(19241/131072:ℚ), (5816677/16777216:ℚ), (-54905/131072:ℚ)]

private def mixed_000110010000011 : ℚ := (407/2048:ℚ)

private def form_000110010000011 : CornerBilinear := cornerBilinearOf 1 shift_000110010000011 mixed_000110010000011

private theorem check_000110010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110010000011) (cross:=mixed_000110010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110010000011) (ps:=profiles) box_000110010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt90 pt88 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw423,pw20,pw16,pw242] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private theorem check_00011001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001000001 :=
  adaptiveCornerCheck_split box_00011001000001 false check_000110010000010 check_000110010000011

private theorem check_0001100100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100100000 :=
  adaptiveCornerCheck_split box_0001100100000 true check_00011001000000 check_00011001000001

private def box_0001100100001 : RayRectangle := box_000110010000.half false true

private def pw467 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (1943493/8388608:ℚ) (984870997670,984870997689) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (8234949/8388608:ℚ) (9711232629798,9711232629803) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (7231547/8388608:ℚ) (7903790097328,7903790097344) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (3254213/8388608:ℚ) (2229429794721,2229429794746) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw467,pw116,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (6940223/33554432:ℚ) (822789923615,822789923632) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (33154623/33554432:ℚ) (9811807201942,9811807201946) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (28711361/33554432:ℚ) (7810956178625,7810956178641) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (12183103/33554432:ℚ) (2007378266840,2007378266865) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw467,pw457,![pw472,pw473,pw474,pw475]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (-55/64:ℚ) (-27/32:ℚ) pw125.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((-55/64:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap69Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw466.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw466 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001100100001 : Fin 3 → ℚ := ![(38665/262144:ℚ), (2906665/8388608:ℚ), (-222251/524288:ℚ)]

private def mixed_0001100100001 : ℚ := (1615/8192:ℚ)

private def form_0001100100001 : CornerBilinear := cornerBilinearOf 1 shift_0001100100001 mixed_0001100100001

private theorem check_0001100100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001100100001) (cross:=mixed_0001100100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001100100001) (ps:=profiles) box_0001100100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt91 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw423,pw20,pw16,pw197] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private theorem check_000110010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110010000 :=
  adaptiveCornerCheck_split box_000110010000 false check_0001100100000 check_0001100100001

private def box_000110010001 : RayRectangle := box_00011001000.half true true

private def box_0001100100010 : RayRectangle := box_000110010001.half false false

private theorem check_0001100100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100100010 :=
  adaptiveCornerCheck_omitted (r:=box_0001100100010) (main:=1) ![⟨(7978319795984,7978319795999),
    (9248618931175,9248618931191),
    (9151649036351,9151649036368)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(1774751145532,1774751145556),
    (5495562684031,5495562684094),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001100100011 : RayRectangle := box_000110010001.half false true

private def box_00011001000110 : RayRectangle := box_0001100100011.half true false

private def pw476 := cornerPower qLo qHi (13/64:ℚ) (799522910413,799522910430) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (6760329/33554432:ℚ) (789244432154,789244432170) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (33499017/33554432:ℚ) (9973837059054,9973837059058) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (28891255/33554432:ℚ) (7888666830468,7888666830483) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (11478921/33554432:ℚ) (1826615262000,1826615262024) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw441,pw476,![pw477,pw478,pw479,pw480]⟩

private def pw481 := cornerPower qLo qHi (12747/65536:ℚ) (746410314399,746410314415) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (64971/65536:ℚ) (9863701925778,9863701925782) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (55861/65536:ℚ) (7763350789233,7763350789249) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (22987/65536:ℚ) (1900403453322,1900403453346) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw467,pw476,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (-7/32:ℚ) (-13/64:ℚ) pw485.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((-7/32:ℚ):ℝ) ((-13/64:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw485 (B:=(13/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011001000110 : Fin 3 → ℚ := ![(20113/131072:ℚ), (5941241/16777216:ℚ), (-101989/262144:ℚ)]

private def mixed_00011001000110 : ℚ := (919/4096:ℚ)

private def form_00011001000110 : CornerBilinear := cornerBilinearOf 1 shift_00011001000110 mixed_00011001000110

private theorem check_00011001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011001000110) (cross:=mixed_00011001000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011001000110) (ps:=profiles) box_00011001000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt94 pt93 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw466,pw20,pw16,pw242] (by decide +kernel) (gx:=gap68Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_00011001000111 : RayRectangle := box_0001100100011.half true true

private theorem check_00011001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001000111 :=
  adaptiveCornerCheck_omitted (r:=box_00011001000111) (main:=1) ![⟨(7751679607929,7751679607945),
    (9151649036351,9151649036368),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(751335153259,751335153276),
    (3936112789734,3936112789804),
    (3756064194031,3756064194101)⟩,⟨(1840611287094,1840611287117),
    (5495562684031,5495562684094),
    (5210760961746,5210760961811)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001100100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100100011 :=
  adaptiveCornerCheck_split box_0001100100011 true check_00011001000110 check_00011001000111

private theorem check_000110010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110010001 :=
  adaptiveCornerCheck_split box_000110010001 false check_0001100100010 check_0001100100011

private theorem check_00011001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001000 :=
  adaptiveCornerCheck_split box_00011001000 true check_000110010000 check_000110010001

private def box_00011001001 : RayRectangle := box_0001100100.half false true

private def pw486 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (3057493/16777216:ℚ) (673210626147,673210626162) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (16688981/16777216:ℚ) (9916771715655,9916771715659) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (14244011/16777216:ℚ) (7714873809380,7714873809396) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (5678933/16777216:ℚ) (1796178101463,1796178101487) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw467,pw486,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (3651057/16777216:ℚ) (891820195096,891820195113) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (16233969/16777216:ℚ) (9491670862605,9491670862611) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (14174735/16777216:ℚ) (7655488409376,7655488409393) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (6796785/16777216:ℚ) (2388002509937,2388002509963) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw491,pw116,![pw492,pw493,pw494,pw495]⟩

private def pw496 := cornerPower qLo qHi (5650731/33554432:ℚ) (594020286554,594020286569) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (32913707/33554432:ℚ) (9699044719500,9699044719505) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (27903701/33554432:ℚ) (7465577243782,7465577243799) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (11942187/33554432:ℚ) (1944827900749,1944827900773) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw491,pw486,![pw496,pw497,pw498,pw499]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw108.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw500 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap72Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw500.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw500 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011001001 : Fin 3 → ℚ := ![(41421/262144:ℚ), (2998101/8388608:ℚ), (-405129/1048576:ℚ)]

private def mixed_00011001001 : ℚ := (7603/32768:ℚ)

private def form_00011001001 : CornerBilinear := cornerBilinearOf 1 shift_00011001001 mixed_00011001001

private theorem check_00011001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011001001) (cross:=mixed_00011001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011001001) (ps:=profiles) box_00011001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt96 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw423,pw20,pw16,pw197] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private theorem check_0001100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100100 :=
  adaptiveCornerCheck_split box_0001100100 false check_00011001000 check_00011001001

private def box_0001100101 : RayRectangle := box_000110010.half true true

private def box_00011001010 : RayRectangle := box_0001100101.half false false

private theorem check_00011001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001010 :=
  adaptiveCornerCheck_omitted (r:=box_00011001010) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00011001011 : RayRectangle := box_0001100101.half false true

private def box_000110010110 : RayRectangle := box_00011001011.half true false

private def box_0001100101100 : RayRectangle := box_000110010110.half false false

private def box_00011001011000 : RayRectangle := box_0001100101100.half true false

private def pw501 := cornerPower qLo qHi (11/64:ℚ) (613537095697,613537095711) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (5705965/33554432:ℚ) (603249406661,603249406676) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (33493229/33554432:ℚ) (9971105844793,9971105844797) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (28372755/33554432:ℚ) (7665456856274,7665456856291) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (10948845/33554432:ℚ) (1694741359390,1694741359414) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw467,pw501,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (5882605/33554432:ℚ) (633115189490,633115189505) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (33145581/33554432:ℚ) (9807566343643,9807566343647) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (28196115/33554432:ℚ) (7589955913846,7589955913863) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (11649773/33554432:ℚ) (1869893315729,1869893315753) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw506,pw486,![pw507,pw508,pw509,pw510]⟩

private def pw511 := cornerPower qLo qHi (5474751/33554432:ℚ) (564967515102,564967515116) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (33262015/33554432:ℚ) (9862227672987,9862227672991) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (28079681/33554432:ℚ) (7540339697952,7540339697970) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (11241919/33554432:ℚ) (1767202619770,1767202619794) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw506,pw501,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def gap73Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-53/64:ℚ) pw515.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-53/64:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw515 (B:=(53/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw516 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private def gap74Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-11/64:ℚ) pw516.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-11/64:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw516 (B:=(11/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011001011000 : Fin 3 → ℚ := ![(43767/262144:ℚ), (773949/2097152:ℚ), (-83859/262144:ℚ)]

private def mixed_00011001011000 : ℚ := (1167/4096:ℚ)

private def form_00011001011000 : CornerBilinear := cornerBilinearOf 1 shift_00011001011000 mixed_00011001011000

private theorem check_00011001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011001011000) (cross:=mixed_00011001011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011001011000) (ps:=profiles) box_00011001011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt99 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw500,pw20,pw16,pw242] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_00011001011001 : RayRectangle := box_0001100101100.half true true

private theorem check_00011001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001011001 :=
  adaptiveCornerCheck_omitted (r:=box_00011001011001) (main:=1) ![⟨(7527459094576,7527459094594),
    (9053944576526,9053944576545),
    (8955486226506,8955486226527)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(569926980189,569926980203),
    (3569670374969,3569670375039),
    (3376097236044,3376097236114)⟩,⟨(1709780940572,1709780940595),
    (5354505562457,5354505562521),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001100101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100101100 :=
  adaptiveCornerCheck_split box_0001100101100 true check_00011001011000 check_00011001011001

private def box_0001100101101 : RayRectangle := box_000110010110.half false true

private def pw517 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (2534841/16777216:ℚ) (500163089773,500163089787) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (16690617/16777216:ℚ) (9918312547474,9918312547477) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (13980231/16777216:ℚ) (7489661256664,7489661256682) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (5418425/16777216:ℚ) (1667347726065,1667347726088) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw506,pw517,![pw518,pw519,pw520,pw521]⟩

private def pw522 := cornerPower qLo qHi (4840407/33554432:ℚ) (464788885345,464788885358) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (33151959/33554432:ℚ) (9810557668404,9810557668408) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (27665449/33554432:ℚ) (7364798273476,7364798273494) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (11131863/33554432:ℚ) (1739860536356,1739860536379) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw491,pw517,![pw522,pw523,pw524,pw525]⟩

private def gap75Cap : ℚ := cornerBlendUpper qHi (-53/64:ℚ) (-13/16:ℚ) pw108.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((-53/64:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw526 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def gap76Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw526.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw526 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001100101101 : Fin 3 → ℚ := ![(5733/32768:ℚ), (6319443/16777216:ℚ), (-18861/65536:ℚ)]

private def mixed_0001100101101 : ℚ := (2599/8192:ℚ)

private def form_0001100101101 : CornerBilinear := cornerBilinearOf 1 shift_0001100101101 mixed_0001100101101

private theorem check_0001100101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001100101101) (cross:=mixed_0001100101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001100101101) (ps:=profiles) box_0001100101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt102 pt98 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw500,pw20,pw125,pw242] (by decide +kernel) (gx:=gap75Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private theorem check_000110010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110010110 :=
  adaptiveCornerCheck_split box_000110010110 false check_0001100101100 check_0001100101101

private def box_000110010111 : RayRectangle := box_00011001011.half true true

private theorem check_000110010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110010111 :=
  adaptiveCornerCheck_omitted (r:=box_000110010111) (main:=1) ![⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (5354505562457,5354505562521),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001011 :=
  adaptiveCornerCheck_split box_00011001011 true check_000110010110 check_000110010111

private theorem check_0001100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100101 :=
  adaptiveCornerCheck_split box_0001100101 false check_00011001010 check_00011001011

private theorem check_000110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110010 :=
  adaptiveCornerCheck_split box_000110010 true check_0001100100 check_0001100101

private def box_000110011 : RayRectangle := box_00011001.half false true

private def box_0001100110 : RayRectangle := box_000110011.half true false

private def pw527 := cornerPower qLo qHi (4728997/33554432:ℚ) (447947646342,447947646355) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (31991973/33554432:ℚ) (9272081116208,9272081116215) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (26728283/33554432:ℚ) (6973314581175,6973314581195) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (13117605/33554432:ℚ) (2256842117442,2256842117468) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw3,pw486,![pw527,pw528,pw529,pw530]⟩

private def gap77Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001100110 : Fin 3 → ℚ := ![(179993/1048576:ℚ), (6182219/16777216:ℚ), (-186243/524288:ℚ)]

private def mixed_0001100110 : ℚ := (17717/65536:ℚ)

private def form_0001100110 : CornerBilinear := cornerBilinearOf 1 shift_0001100110 mixed_0001100110

private theorem check_0001100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001100110) (cross:=mixed_0001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001100110) (ps:=profiles) box_0001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt98 pt84 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw466,pw20,pw16,pw152] (by decide +kernel) (gx:=gap77Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_0001100111 : RayRectangle := box_000110011.half true true

private def pw531 := cornerPower qLo qHi (2021463/16777216:ℚ) (349408701647,349408701658) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (16701527/16777216:ℚ) (9928590157975,9928590157978) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (13707177/16777216:ℚ) (7259134936110,7259134936128) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (5167191/16777216:ℚ) (1546487987609,1546487987632) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw491,pw17,![pw531,pw532,pw533,pw534]⟩

private def pw535 := cornerPower qLo qHi (1574363/16777216:ℚ) (235108714014,235108714023) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (16254427/16777216:ℚ) (9510636181086,9510636181092) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (13105701/16777216:ℚ) (6760790712646,6760790712667) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (5768667/16777216:ℚ) (1841369608151,1841369608175) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw535,pw536,pw537,pw538]⟩

private def pw539 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap78Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw539.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw539 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001100111 : Fin 3 → ℚ := ![(52361/262144:ℚ), (836977/2097152:ℚ), (-201287/1048576:ℚ)]

private def mixed_0001100111 : ℚ := (13767/32768:ℚ)

private def form_0001100111 : CornerBilinear := cornerBilinearOf 1 shift_0001100111 mixed_0001100111

private theorem check_0001100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001100111) (cross:=mixed_0001100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001100111) (ps:=profiles) box_0001100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt105 pt104 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw500,pw20,pw125,pw197] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private theorem check_000110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110011 :=
  adaptiveCornerCheck_split box_000110011 true check_0001100110 check_0001100111

private theorem check_00011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011001 :=
  adaptiveCornerCheck_split box_00011001 false check_000110010 check_000110011

private theorem check_0001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001100 :=
  adaptiveCornerCheck_split box_0001100 false check_00011000 check_00011001

private def box_0001101 : RayRectangle := box_000110.half true true

private def box_00011010 : RayRectangle := box_0001101.half false false

private def box_000110100 : RayRectangle := box_00011010.half true false

private def box_0001101000 : RayRectangle := box_000110100.half false false

private theorem check_0001101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101000 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0001101000) (main:=1) ![(945701/1048576:ℚ), (1:ℚ), (97/8192:ℚ)] ![(1:ℚ), (1:ℚ), (4871/131072:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private def box_0001101001 : RayRectangle := box_000110100.half false true

private theorem check_0001101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101001 :=
  adaptiveCornerCheck_omitted (r:=box_0001101001) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110100 :=
  adaptiveCornerCheck_split box_000110100 false check_0001101000 check_0001101001

private def box_000110101 : RayRectangle := box_00011010.half true true

private def box_0001101010 : RayRectangle := box_000110101.half true false

private def box_00011010100 : RayRectangle := box_0001101010.half false false

private theorem check_00011010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011010100 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_00011010100) (main:=1) ![(945701/1048576:ℚ), (1:ℚ), (1/256:ℚ)] ![(1:ℚ), (1:ℚ), (3251/262144:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private def box_00011010101 : RayRectangle := box_0001101010.half false true

private theorem check_00011010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011010101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_00011010101) (main:=1) ![(423431/524288:ℚ), (1:ℚ), (1/256:ℚ)] ![(29585/32768:ℚ), (1:ℚ), (3251/262144:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0001101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101010 :=
  adaptiveCornerCheck_split box_0001101010 false check_00011010100 check_00011010101

private def box_0001101011 : RayRectangle := box_000110101.half true true

private def box_00011010110 : RayRectangle := box_0001101011.half false false

private theorem check_00011010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011010110 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_00011010110) (main:=1) ![(945701/1048576:ℚ), (1:ℚ), (0:ℚ)] ![(1:ℚ), (1:ℚ), (1085/262144:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private def box_00011010111 : RayRectangle := box_0001101011.half false true

private theorem check_00011010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_00011010111) (main:=1) ![(423431/524288:ℚ), (1:ℚ), (0:ℚ)] ![(29585/32768:ℚ), (1:ℚ), (1085/262144:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0001101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101011 :=
  adaptiveCornerCheck_split box_0001101011 false check_00011010110 check_00011010111

private theorem check_000110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110101 :=
  adaptiveCornerCheck_split box_000110101 true check_0001101010 check_0001101011

private theorem check_00011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011010 :=
  adaptiveCornerCheck_split box_00011010 true check_000110100 check_000110101

private def box_00011011 : RayRectangle := box_0001101.half false true

private def box_000110110 : RayRectangle := box_00011011.half true false

private def box_0001101100 : RayRectangle := box_000110110.half false false

private theorem check_0001101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101100 :=
  adaptiveCornerCheck_omitted (r:=box_0001101100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001101101 : RayRectangle := box_000110110.half false true

private def box_00011011010 : RayRectangle := box_0001101101.half false false

private def box_000110110100 : RayRectangle := box_00011011010.half true false

private theorem check_000110110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110110100 :=
  adaptiveCornerCheck_omitted (r:=box_000110110100) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2962962962958,2962962963027),
    (2504042796019,2504042796085)⟩,⟨(1582545579396,1582545579418),
    (5354505562457,5354505562521),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000110110101 : RayRectangle := box_00011011010.half true true

private theorem check_000110110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110110101 :=
  adaptiveCornerCheck_omitted (r:=box_000110110101) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011011010 :=
  adaptiveCornerCheck_split box_00011011010 true check_000110110100 check_000110110101

private def box_00011011011 : RayRectangle := box_0001101101.half false true

private def box_000110110110 : RayRectangle := box_00011011011.half true false

private def pw540 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (1796837/16777216:ℚ) (289902264634,289902264644) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (16476901/16777216:ℚ) (9717778095773,9717778095778) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (13407515/16777216:ℚ) (7009219465102,7009219465122) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (5466853/16777216:ℚ) (1691028781303,1691028781326) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw540,pw17,![pw541,pw542,pw543,pw544]⟩

private def pw545 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (1410641/16777216:ℚ) (197553370788,197553370796) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (16614993/16777216:ℚ) (9847180098831,9847180098835) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (13269423/16777216:ℚ) (6895142819825,6895142819845) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (5080657/16777216:ℚ) (1505640968670,1505640968692) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw540,pw545,![pw546,pw547,pw548,pw549]⟩

private def pw550 := cornerPower qLo qHi (2387401/33554432:ℚ) (151614653643,151614653651) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (32796105/33554432:ℚ) (9644175151394,9644175151399) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (25924151/33554432:ℚ) (6643735333980,6643735334001) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (10776009/33554432:ℚ) (1652535369045,1652535369068) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw3,pw545,![pw550,pw551,pw552,pw553]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw554 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap80Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw554.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw554 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000110110110 : Fin 3 → ℚ := ![(15451/65536:ℚ), (3632161/8388608:ℚ), (28571/524288:ℚ)]

private def mixed_000110110110 : ℚ := (11067/16384:ℚ)

private def form_000110110110 : CornerBilinear := cornerBilinearOf 1 shift_000110110110 mixed_000110110110

private theorem check_000110110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110110110) (cross:=mixed_000110110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110110110) (ps:=profiles) box_000110110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt108 pt106 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw539,pw20,pw108,pw242] (by decide +kernel) (gx:=gap79Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_000110110111 : RayRectangle := box_00011011011.half true true

private theorem check_000110110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110110111 :=
  adaptiveCornerCheck_omitted (r:=box_000110110111) (main:=1) ![⟨(6548922897766,6548922897788),
    (8655380965571,8655380965596),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(1582545579396,1582545579418),
    (5354505562457,5354505562521),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011011011 :=
  adaptiveCornerCheck_split box_00011011011 true check_000110110110 check_000110110111

private theorem check_0001101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101101 :=
  adaptiveCornerCheck_split box_0001101101 false check_00011011010 check_00011011011

private theorem check_000110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110110 :=
  adaptiveCornerCheck_split box_000110110 false check_0001101100 check_0001101101

private def box_000110111 : RayRectangle := box_00011011.half true true

private theorem check_000110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110111 :=
  adaptiveCornerCheck_omitted (r:=box_000110111) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011011 :=
  adaptiveCornerCheck_split box_00011011 true check_000110110 check_000110111

private theorem check_0001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001101 :=
  adaptiveCornerCheck_split box_0001101 false check_00011010 check_00011011

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_split box_000110 true check_0001100 check_0001101

private def box_000111 : RayRectangle := box_00011.half false true

private def box_0001110 : RayRectangle := box_000111.half true false

private def pw555 := cornerPower qLo qHi (14777/16777216:ℚ) (143789697,143789700) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (14694841/16777216:ℚ) (8105456435990,8105456436004) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (10470983/16777216:ℚ) (4737036789694,4737036789721) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (8403385/16777216:ℚ) (3342644792770,3342644792798) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw88,pw17,![pw555,pw556,pw557,pw558]⟩

private def gap81Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw539.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw539 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001110 : Fin 3 → ℚ := ![(1619715/4194304:ℚ), (4494119/8388608:ℚ), (129241/524288:ℚ)]

private def mixed_0001110 : ℚ := (544583/524288:ℚ)

private def form_0001110 : CornerBilinear := cornerBilinearOf 1 shift_0001110 mixed_0001110

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001110) (cross:=mixed_0001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001110) (ps:=profiles) box_0001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt106 pt85 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw466,pw20,pw108,pw56] (by decide +kernel) (gx:=gap14Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private def box_000111100 : RayRectangle := box_00011110.half true false

private def pw559 := cornerPower qLo qHi (1654155/33554432:ℚ) (84757613534,84757613540) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (33111435/33554432:ℚ) (9791557367743,9791557367747) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (25608821/33554432:ℚ) (6516108605860,6516108605881) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (10042763/33554432:ℚ) (1477894427265,1477894427287) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw559,pw560,pw561,pw562]⟩

private def pw563 := cornerPower qLo qHi (1434241/33554432:ℚ) (67605782585,67605782591) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (30794369/33554432:ℚ) (8728002164483,8728002164494) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (23731583/33554432:ℚ) (5775437595235,5775437595260) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (14017153/33554432:ℚ) (2507012170346,2507012170373) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw23,pw17,![pw563,pw564,pw565,pw566]⟩

private def pw567 := cornerPower qLo qHi (85527/16777216:ℚ) (2324280665,2324280668) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (15814167/16777216:ℚ) (9105595339792,9105595339801) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (11448809/16777216:ℚ) (5457079488764,5457079488790) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (6376983/16777216:ℚ) (2158489321455,2158489321481) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw23,pw15,![pw567,pw568,pw569,pw570]⟩

private def pw571 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap82Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw571.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw571 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000111100 : Fin 3 → ℚ := ![(845435/2097152:ℚ), (4713249/8388608:ℚ), (942309/1048576:ℚ)]

private def mixed_000111100 : ℚ := (28923/16384:ℚ)

private def form_000111100 : CornerBilinear := cornerBilinearOf 1 shift_000111100 mixed_000111100

private theorem check_000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111100) (cross:=mixed_000111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111100) (ps:=profiles) box_000111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt111 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw539,pw20,pw39,pw182] (by decide +kernel) (gx:=gap3Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private def box_000111101 : RayRectangle := box_00011110.half true true

private def box_0001111010 : RayRectangle := box_000111101.half false false

private def box_00011110100 : RayRectangle := box_0001111010.half true false

private def pw572 := cornerPower qLo qHi (962621/33554432:ℚ) (35935273749,35935273753) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (33468477/33554432:ℚ) (9959429102275,9959429102278) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (25251779/33554432:ℚ) (6372705358300,6372705358322) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (9351229/33554432:ℚ) (1319878963391,1319878963412) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw3,pw36,![pw572,pw573,pw574,pw575]⟩

private def pw576 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (214411/8388608:ℚ) (29925252072,29925252076) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (8078731/8388608:ℚ) (9420869977492,9420869977499) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (6077045/8388608:ℚ) (5999420389155,5999420389178) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (2835851/8388608:ℚ) (1792554518508,1792554518532) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw576,pw15,![pw577,pw578,pw579,pw580]⟩

private def pw581 := cornerPower qLo qHi (255749/33554432:ℚ) (4396944101,4396944104) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (32761605/33554432:ℚ) (9628100289693,9628100289699) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (23861499/33554432:ℚ) (5825629550233,5825629550257) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (10741509/33554432:ℚ) (1644157687221,1644157687244) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw576,pw36,![pw581,pw582,pw583,pw584]⟩

private def pw585 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap83Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw585.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw585 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw586 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap84Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw586.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw586 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110100 : Fin 3 → ℚ := ![(431343/1048576:ℚ), (9641507/16777216:ℚ), (454211/262144:ℚ)]

private def mixed_00011110100 : ℚ := (89639/32768:ℚ)

private def form_00011110100 : CornerBilinear := cornerBilinearOf 1 shift_00011110100 mixed_00011110100

private theorem check_00011110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110100) (cross:=mixed_00011110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110100) (ps:=profiles) box_00011110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt114 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw571,pw20,pw39,pw276] (by decide +kernel) (gx:=gap83Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel) hx hy)

private def box_00011110101 : RayRectangle := box_0001111010.half true true

private theorem check_00011110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110101 :=
  adaptiveCornerCheck_omitted (r:=box_00011110101) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010 :=
  adaptiveCornerCheck_split box_0001111010 true check_00011110100 check_00011110101

private def box_0001111011 : RayRectangle := box_000111101.half false true

private def box_00011110110 : RayRectangle := box_0001111011.half true false

private def pw587 := cornerPower qLo qHi (186801/33554432:ℚ) (2672433984,2672433987) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (32319055/33554432:ℚ) (9422778856030,9422778856036) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (22206897/33554432:ℚ) (5198480640896,5198480640922) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (12396111/33554432:ℚ) (2063289116607,2063289116632) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw23,pw36,![pw587,pw588,pw589,pw590]⟩

private def gap85Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw38.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110110 : Fin 3 → ℚ := ![(425033/524288:ℚ), (3561865/4194304:ℚ), (2606833/524288:ℚ)]

private def mixed_00011110110 : ℚ := (30505/4096:ℚ)

private def form_00011110110 : CornerBilinear := cornerBilinearOf 1 shift_00011110110 mixed_00011110110

private theorem check_00011110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110110) (cross:=mixed_00011110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110110) (ps:=profiles) box_00011110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt116 pt113 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw586,pw20,pw18,pw197] (by decide +kernel) (gx:=gap85Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel) hx hy)

private def box_00011110111 : RayRectangle := box_0001111011.half true true

private def box_000111101110 : RayRectangle := box_00011110111.half true false

private def pw591 := cornerPower qLo qHi (1039/1048576:ℚ) (173299546,173299549) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (1033231/1048576:ℚ) (9769049285151,9769049285155) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (736241/1048576:ℚ) (5709283315805,5709283315830) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (328719/1048576:ℚ) (1590506132242,1590506132265) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw576,pw55,![pw591,pw592,pw593,pw594]⟩

private def pw595 := cornerPower qLo qHi (463319/33554432:ℚ) (11276547156,11276547160) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (32566825/33554432:ℚ) (9537530719149,9537530719155) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (21959127/33554432:ℚ) (5106851312189,5106851312215) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (12119593/33554432:ℚ) (1990817926563,1990817926588) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw23,pw55,![pw595,pw596,pw597,pw598]⟩

private def pw599 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap86Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw599.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw599 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000111101110 : Fin 3 → ℚ := ![(62249/131072:ℚ), (10531539/16777216:ℚ), (-34659/16384:ℚ)]

private def mixed_000111101110 : ℚ := (-54017/16384:ℚ)

private def form_000111101110 : CornerBilinear := cornerBilinearOf 1 shift_000111101110 mixed_000111101110

private theorem check_000111101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111101110) (cross:=mixed_000111101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111101110) (ps:=profiles) box_000111101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt118 pt117 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw586,pw20,pw107,pw242] (by decide +kernel) (gx:=gap85Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel) hx hy)

private def box_000111101111 : RayRectangle := box_00011110111.half true true

private def pw600 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (52117/16777216:ℚ) (1060047596,1060047599) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (16725099/16777216:ℚ) (9950809235897,9950809235900) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (11586453/16777216:ℚ) (5561430866806,5561430866831) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (5190763/16777216:ℚ) (1557684587783,1557684587806) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw576,pw600,![pw601,pw602,pw603,pw604]⟩

private def pw605 := cornerPower qLo qHi (776141/33554432:ℚ) (25544867562,25544867566) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (32778291/33554432:ℚ) (9635873695703,9635873695709) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (21747661/33554432:ℚ) (5029124458185,5029124458211) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (11806771/33554432:ℚ) (1909990859701,1909990859725) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw23,pw600,![pw605,pw606,pw607,pw608]⟩

private def gap87Cap : ℚ := 4*(pw53.cert.values.hi)

private theorem gap87 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_uniform pw53 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_000111101111 : Fin 3 → ℚ := ![(376669/1048576:ℚ), (9282005/16777216:ℚ), (-902039/131072:ℚ)]

private def mixed_000111101111 : ℚ := (-43835/4096:ℚ)

private def form_000111101111 : CornerBilinear := cornerBilinearOf 1 shift_000111101111 mixed_000111101111

private theorem check_000111101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111101111) (cross:=mixed_000111101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111101111) (ps:=profiles) box_000111101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt120 pt119 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw586,pw20,pw107,pw242] (by decide +kernel) (gx:=gap85Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private theorem check_00011110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110111 :=
  adaptiveCornerCheck_split box_00011110111 true check_000111101110 check_000111101111

private theorem check_0001111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111011 :=
  adaptiveCornerCheck_split box_0001111011 true check_00011110110 check_00011110111

private theorem check_000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101 :=
  adaptiveCornerCheck_split box_000111101 false check_0001111010 check_0001111011

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_split box_00011110 true check_000111100 check_000111101

private def box_00011111 : RayRectangle := box_0001111.half false true

private def pw609 := cornerPower qLo qHi (2494945/33554432:ℚ) (162581225991,162581225998) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (31059487/33554432:ℚ) (8847398954661,8847398954672) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (19272161/33554432:ℚ) (4152504964295,4152504964323) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (14282271/33554432:ℚ) (2582581312882,2582581312909) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw88,pw600,![pw609,pw610,pw611,pw612]⟩

private def gap88Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap88 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00011111 : Fin 3 → ℚ := ![(94587/524288:ℚ), (7407055/16777216:ℚ), (-1683815/2097152:ℚ)]

private def mixed_00011111 : ℚ := (-314117/262144:ℚ)

private def form_00011111 : CornerBilinear := cornerBilinearOf 1 shift_00011111 mixed_00011111

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011111) (cross:=mixed_00011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011111) (ps:=profiles) box_00011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt121 pt110 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw554,pw20,pw107,pw82] (by decide +kernel) (gx:=gap12Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_split box_0001111 false check_00011110 check_00011111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 true check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_00100000) (main:=1) ![(423431/524288:ℚ), (1:ℚ), (0:ℚ)] ![(1:ℚ), (1:ℚ), (4871/131072:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private def box_00100001 : RayRectangle := box_0010000.half false true

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100001) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw613 := cornerPower qLo qHi (144831/33554432:ℚ) (1785420952,1785420955) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (37603905/33554432:ℚ) (11979226788549,11979226788566) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (29504959/33554432:ℚ) (8155904199938,8155904199952) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw613,pw614,pw615,pw613]⟩

private def pw616 := cornerPower qLo qHi (696543/8388608:ℚ) (193670960965,193670960973) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (9789217/8388608:ℚ) (12772752688703,12772752688727) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (6987999/8388608:ℚ) (7486067268650,7486067268668) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw0,pw116,![pw616,pw617,pw618,pw616]⟩

private def pw619 := cornerPower qLo qHi (3201881/33554432:ℚ) (241430373066,241430373075) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (34546855/33554432:ℚ) (10472815360705,10472815360711) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (24173401/33554432:ℚ) (5946783202687,5946783202711) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (5186727/33554432:ℚ) (518588463403,518588463417) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw619,pw620,pw621,pw622]⟩

private def pw623 := cornerPower qLo qHi (6427427/33554432:ℚ) (728538022736,728538022752) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (35515613/33554432:ℚ) (10942085677193,10942085677202) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (23204643/33554432:ℚ) (5573508026418,5573508026442) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (1961181/33554432:ℚ) (111012832892,111012832898) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw3,pw116,![pw623,pw624,pw625,pw626]⟩

private def gap89Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw539.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw539 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw627 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_0010001 : Fin 3 → ℚ := ![(1721459/4194304:ℚ), (4691173/8388608:ℚ), (-2881009/2097152:ℚ)]

private def mixed_0010001 : ℚ := (-584205/524288:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt124 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw466,pw627,pw117,pw526] (by decide +kernel) (gx:=gap1Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def box_001001000 : RayRectangle := box_00100100.half true false

private def box_0010010000 : RayRectangle := box_001001000.half true false

private theorem check_0010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010000 :=
  adaptiveCornerCheck_omitted (r:=box_0010010000) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(1458978784957,1458978784979),
    (5634096291049,5634096291111),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010010001 : RayRectangle := box_001001000.half true true

private theorem check_0010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010001 :=
  adaptiveCornerCheck_omitted (r:=box_0010010001) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(1223172958066,1223172958086),
    (5354505562457,5354505562521),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001000 :=
  adaptiveCornerCheck_split box_001001000 true check_0010010000 check_0010010001

private def box_001001001 : RayRectangle := box_00100100.half true true

private theorem check_001001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_001001001) (main:=1) ![(494319/1048576:ℚ), (1:ℚ), (97/8192:ℚ)] ![(664937/1048576:ℚ), (1:ℚ), (4871/131072:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_00100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_split box_00100100 true check_001001000 check_001001001

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private def box_0010010100 : RayRectangle := box_001001010.half false false

private def box_00100101000 : RayRectangle := box_0010010100.half true false

private def pw628 := cornerPower qLo qHi (730807/16777216:ℚ) (69662214404,69662214409) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (16570697/16777216:ℚ) (9805602795632,9805602795636) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (10692279/16777216:ℚ) (4896691002799,4896691002825) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (5560649/16777216:ℚ) (1737244074002,1737244074026) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw23,pw36,![pw628,pw629,pw630,pw631]⟩

private def pw632 := cornerPower qLo qHi (799625/16777216:ℚ) (80342144401,80342144406) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (15977591/16777216:ℚ) (9255186409514,9255186409522) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (10236809/16777216:ℚ) (4570228370773,4570228370800) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (6540407/16777216:ℚ) (2246817895672,2246817895698) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw57,pw600,![pw632,pw633,pw634,pw635]⟩

private def pw636 := cornerPower qLo qHi (1171893/16777216:ℚ) (147248108465,147248108473) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (16129611/16777216:ℚ) (9395144787465,9395144787472) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (10084789/16777216:ℚ) (4463126103022,4463126103049) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (6168139/16777216:ℚ) (2047526785420,2047526785445) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw57,pw36,![pw636,pw637,pw638,pw639]⟩

private def gap90Cap : ℚ := 4*(pw55.cert.values.hi)

private theorem gap90 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00100101000 : Fin 3 → ℚ := ![(225467/1048576:ℚ), (7769985/16777216:ℚ), (-751815/524288:ℚ)]

private def mixed_00100101000 : ℚ := (-59063/32768:ℚ)

private def form_00100101000 : CornerBilinear := cornerBilinearOf 1 shift_00100101000 mixed_00100101000

private theorem check_00100101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100101000) (cross:=mixed_00100101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100101000) (ps:=profiles) box_00100101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt127 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw554,pw20,pw72,pw197] (by decide +kernel) (gx:=gap7Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private def box_00100101001 : RayRectangle := box_0010010100.half true true

private theorem check_00100101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101001 :=
  adaptiveCornerCheck_omitted (r:=box_00100101001) (main:=1) ![⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010100 :=
  adaptiveCornerCheck_split box_0010010100 true check_00100101000 check_00100101001

private def box_0010010101 : RayRectangle := box_001001010.half false true

private def pw640 := cornerPower qLo qHi (3117393/33554432:ℚ) (231411392442,231411392451) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (32534191/33554432:ℚ) (9522387350019,9522387350025) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (19894609/33554432:ℚ) (4367074055156,4367074055183) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (11562671/33554432:ℚ) (1847783010224,1847783010248) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw57,pw15,![pw640,pw641,pw642,pw643]⟩

private def pw644 := cornerPower qLo qHi (4078557/33554432:ℚ) (354301998969,354301998980) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (31573027/33554432:ℚ) (9080371633945,9080371633954) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (18758621/33554432:ℚ) (3978499730324,3978499730352) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (12698659/33554432:ℚ) (2143672596047,2143672596072) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw88,pw15,![pw644,pw645,pw646,pw647]⟩

private def gap91Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw98.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap92Cap : ℚ := 4*(pw36.cert.values.hi)

private theorem gap92 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_uniform pw36 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010010101 : Fin 3 → ℚ := ![(152881/1048576:ℚ), (7116711/16777216:ℚ), (-264697/262144:ℚ)]

private def mixed_0010010101 : ℚ := (-65469/65536:ℚ)

private def form_0010010101 : CornerBilinear := cornerBilinearOf 1 shift_0010010101 mixed_0010010101

private theorem check_0010010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010010101) (cross:=mixed_0010010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010010101) (ps:=profiles) box_0010010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt130 pt122 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw539,pw20,pw38,pw182] (by decide +kernel) (gx:=gap91Cap) (gy:=gap92Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) hp (by decide +kernel) hx hy)

private theorem check_001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_split box_001001010 false check_0010010100 check_0010010101

private def box_001001011 : RayRectangle := box_00100101.half true true

private theorem check_001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_omitted (r:=box_001001011) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half true true

private theorem check_0010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_omitted (r:=box_0010011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half false false

private def pw648 := cornerPower qLo qHi (9263465/33554432:ℚ) (1300299288760,1300299288780) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (41068183/33554432:ℚ) (13774927775062,13774927775095) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (26040681/33554432:ℚ) (6691130577893,6691130577914) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw0,pw88,![pw648,pw649,pw650,pw648]⟩

private def pw651 := cornerPower qLo qHi (1661695/4194304:ℚ) (2305010782104,2305010782129) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (4629761/4194304:ℚ) (11694799472660,11694799472675) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (2710271/4194304:ℚ) (5005141052861,5005141052887) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (613119/4194304:ℚ) (474650382679,474650382691) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw3,pw88,![pw651,pw652,pw653,pw654]⟩

private def gap93Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw423.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw423 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw655 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(941889/4194304:ℚ), (7458677/16777216:ℚ), (-3838349/4194304:ℚ)]

private def mixed_001010 : ℚ := (-48605/131072:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 1 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt132 pt126 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw197,pw655,pw125,pw394] (by decide +kernel) (gx:=gap1Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half false true

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_001011) (main:=1) ![(345901/1048576:ℚ), (1:ℚ), (14263/131072:ℚ)] ![(664937/1048576:ℚ), (1:ℚ), (349921/1048576:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 false check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_00110) (main:=1) ![(165439/262144:ℚ), (1:ℚ), (345901/1048576:ℚ)] ![(1:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half false true

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_omitted (r:=box_00111) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw656 := cornerPower qLo qHi (19127757/33554432:ℚ) (4103298273848,4103298273875) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (22815283/33554432:ℚ) (5426011278233,5426011278258) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (44293581/33554432:ℚ) (15528591190858,15528591190907) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw116,pw0,![pw656,pw656,pw657,pw658]⟩

private def pw659 := cornerPower qLo qHi (1272419/8388608:ℚ) (503293130558,503293130571) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (5466723/8388608:ℚ) (5072895141143,5072895141169) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (5019037/8388608:ℚ) (4430402696298,4430402696326) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (7563875/8388608:ℚ) (8487171486213,8487171486225) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw116,pw88,![pw659,pw660,pw661,pw662]⟩

private def pw663 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(114057/4194304:ℚ), (937141/4194304:ℚ), (-5493313/8388608:ℚ)]

private def mixed_01000 : ℚ := (305/4096:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw39,pw108,pw663] (by decide +kernel) (gx:=gap63Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw664 := cornerPower qLo qHi (6465965/33554432:ℚ) (735473614952,735473614968) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (27088467/33554432:ℚ) (7122840613186,7122840613206) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (14854573/33554432:ℚ) (2748514709905,2748514709931) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (18699859/33554432:ℚ) (3958764794183,3958764794211) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw116,pw600,![pw664,pw665,pw666,pw667]⟩

private def gap94Cap : ℚ := 4*(pw116.cert.values.hi)

private theorem gap94 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_uniform pw116 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01001 : Fin 3 → ℚ := ![(55821/1048576:ℚ), (6340231/16777216:ℚ), (-1450823/4194304:ℚ)]

private def mixed_01001 : ℚ := (265387/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt122 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw394,pw37,pw18,pw117] (by decide +kernel) (gx:=gap63Cap) (gy:=gap94Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw668 := cornerPower qLo qHi (15210415/33554432:ℚ) (2853598660767,2853598660794) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (18344017/33554432:ℚ) (3840032944181,3840032944209) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (48764847/33554432:ℚ) (18085466523349,18085466523424) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw600,pw0,![pw668,pw668,pw669,pw670]⟩

private def pw671 := cornerPower qLo qHi (11144999/33554432:ℚ) (1743115742956,1743115742980) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (22409433/33554432:ℚ) (5273827521843,5273827521869) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw600,pw600,![pw671,pw672,pw671,pw672]⟩

private def gap95Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap95 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap96Cap : ℚ := 4*(pw88.cert.values.hi)

private theorem gap96 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_uniform pw88 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw673 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-242365/2097152:ℚ), (5632217/16777216:ℚ), (-4789099/8388608:ℚ)]

private def mixed_0101 : ℚ := (-190423/1048576:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt136 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw108,pw585,pw673] (by decide +kernel) (gx:=gap95Cap) (gy:=gap96Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def pw674 := cornerPower qLo qHi (5726219/33554432:ℚ) (606646817168,606646817183) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (32022517/33554432:ℚ) (9286115790597,9286115790605) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (18309131/33554432:ℚ) (3828464659291,3828464659319) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (11050997/33554432:ℚ) (1719870808483,1719870808507) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw88,pw17,![pw674,pw675,pw676,pw677]⟩

private def pw678 := cornerPower qLo qHi (4419387/33554432:ℚ) (402363205474,402363205485) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (29135045/33554432:ℚ) (7994431682351,7994431682366) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (17002299/33554432:ℚ) (3404490427547,3404490427575) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (16552133/33554432:ℚ) (3262732495728,3262732495755) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw233,pw600,![pw678,pw679,pw680,pw681]⟩

private def pw682 := cornerPower qLo qHi (7800727/33554432:ℚ) (990248703722,990248703740) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (29948009/33554432:ℚ) (8350865370898,8350865370911) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (16189335/33554432:ℚ) (3150114006603,3150114006630) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (13170793/33554432:ℚ) (2271363023900,2271363023926) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw233,pw17,![pw682,pw683,pw684,pw685]⟩

private def gap97Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap97 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100000 : Fin 3 → ℚ := ![(86355/1048576:ℚ), (6584503/16777216:ℚ), (-867193/1048576:ℚ)]

private def mixed_01100000 : ℚ := (-75033/131072:ℚ)

private def form_01100000 : CornerBilinear := cornerBilinearOf 1 shift_01100000 mixed_01100000

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000) (cross:=mixed_01100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000) (ps:=profiles) box_01100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt139 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw423,pw19,pw56,pw98] (by decide +kernel) (gx:=gap36Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_01100001 : RayRectangle := box_0110000.half true true

private def pw686 := cornerPower qLo qHi (9139411/33554432:ℚ) (1272808193381,1272808193402) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (32803629/33554432:ℚ) (9647682183476,9647682183481) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (17528019/33554432:ℚ) (3572839780344,3572839780372) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (7637805/33554432:ℚ) (957669603627,957669603645) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw88,pw116,![pw686,pw687,pw688,pw689]⟩

private def pw690 := cornerPower qLo qHi (2825949/8388608:ℚ) (1782644216081,1782644216104) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (7659811/8388608:ℚ) (8658419103275,8658419103287) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (3874525/8388608:ℚ) (2939614351370,2939614351398) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (2416931/8388608:ℚ) (1391379541131,1391379541152) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw233,pw116,![pw690,pw691,pw692,pw693]⟩

private def shift_01100001 : Fin 3 → ℚ := ![(112521/2097152:ℚ), (6525665/16777216:ℚ), (-418887/524288:ℚ)]

private def mixed_01100001 : ℚ := (-89877/262144:ℚ)

private def form_01100001 : CornerBilinear := cornerBilinearOf 1 shift_01100001 mixed_01100001

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100001) (cross:=mixed_01100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100001) (ps:=profiles) box_01100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt142 pt141 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw276,pw20,pw71,pw197] (by decide +kernel) (gx:=gap36Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 true check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half false true

private def pw694 := cornerPower qLo qHi (3382693/8388608:ℚ) (2370541133466,2370541133492) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (7103067/8388608:ℚ) (7682383558680,7682383558696) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (2908763/8388608:ℚ) (1866149666906,1866149666930) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw116,pw116,![pw694,pw695,pw694,pw696]⟩

private def gap98Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap98 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001 : Fin 3 → ℚ := ![(25287/1048576:ℚ), (6218095/16777216:ℚ), (-3231299/4194304:ℚ)]

private def mixed_0110001 : ℚ := (-90199/262144:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt143 pt136 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw197,pw37,pw82,pw71] (by decide +kernel) (gx:=gap62Cap) (gy:=gap98Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) hp (by decide +kernel) hx hy)

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 false check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011001) (main:=1) ![(14263/131072:ℚ), (1:ℚ), (14263/131072:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (349921/1048576:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01101) (main:=1) ![(14263/131072:ℚ), (1:ℚ), (345901/1048576:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw697 := cornerPower qLo qHi (20710349/33554432:ℚ) (4654267463147,4654267463174) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (29621299/33554432:ℚ) (8206934186068,8206934186082) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (12321741/33554432:ℚ) (2043703915746,2043703915771) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (4455475/33554432:ℚ) (407583234020,407583234032) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw116,pw88,![pw697,pw698,pw699,pw700]⟩

private def pw701 := cornerPower qLo qHi (25414429/33554432:ℚ) (6437886444677,6437886444699) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (24917219/33554432:ℚ) (6239403696805,6239403696827) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (8637213/33554432:ℚ) (1163752765821,1163752765841) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (8140003/33554432:ℚ) (1059374278285,1059374278304) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw600,pw88,![pw701,pw702,pw703,pw704]⟩

private def gap99Cap : ℚ := 4*(pw116.cert.values.hi)

private theorem gap99 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_uniform pw116 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-242365/2097152:ℚ), (5632217/16777216:ℚ), (-2940411/4194304:ℚ)]

private def mixed_01110 : ℚ := (-12523/1048576:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt145 pt138 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw117,pw152,pw585] (by decide +kernel) (gx:=gap95Cap) (gy:=gap99Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01111) (main:=1) ![(0:ℚ), (1:ℚ), (345901/1048576:ℚ)] ![(29193/262144:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half false false

private def pw705 := cornerPower qLo qHi (10131555/8388608:ℚ) (13487922511432,13487922511462) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (6645661/8388608:ℚ) (6913187285848,6913187285868) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (1742947/8388608:ℚ) (828728977894,828728977910) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw600,pw0,![pw705,pw706,pw707,pw707]⟩

private def pw708 := cornerPower qLo qHi (7428633/33554432:ℚ) (916434836110,916434836127) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (9348583/33554432:ℚ) (1319287077073,1319287077094) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (57760281/33554432:ℚ) (23651572080035,23651572080175) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw88,pw0,![pw708,pw708,pw709,pw710]⟩

private def pw711 := cornerPower qLo qHi (51615339/33554432:ℚ) (19789452591806,19789452591900) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (15493525/33554432:ℚ) (2938239092388,2938239092416) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (1283691/33554432:ℚ) (56708669224,56708669229) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw88,pw0,![pw711,pw712,pw713,pw713]⟩

private def gap100Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap100 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw714 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def pw715 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_10 : Fin 3 → ℚ := ![(-2093685/16777216:ℚ), (8238627/33554432:ℚ), (-22182203/33554432:ℚ)]

private def mixed_10 : ℚ := (-3307337/16777216:ℚ)

private def form_10 : CornerBilinear := cornerBilinearOf 1 shift_10 mixed_10

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10) (cross:=mixed_10)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10) (ps:=profiles) box_10 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt147 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw714,pw108,pw71,pw715] (by decide +kernel) (gx:=gap99Cap) (gy:=gap100Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) hp (by decide +kernel) hx hy)

private def box_11 : RayRectangle := box_1.half false true

private def pw716 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw716,pw716,pw716,pw717]⟩

private def pw718 := cornerPower qLo qHi (64194231/33554432:ℚ) (27961278013987,27961278014183) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (2914633/33554432:ℚ) (208013566855,208013566863) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw718,pw719,pw719,pw719]⟩

private def gap101Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw98.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw720 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw721 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_11 : Fin 3 → ℚ := ![(-1628157/8388608:ℚ), (1175157/4194304:ℚ), (-10182643/16777216:ℚ)]

private def mixed_11 : ℚ := (-2562127/8388608:ℚ)

private def form_11 : CornerBilinear := cornerBilinearOf 1 shift_11 mixed_11

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11) (cross:=mixed_11)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11) (ps:=profiles) box_11 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt149 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw720,pw152,pw394,pw721] (by decide +kernel) (gx:=gap101Cap) (gy:=gap100Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) hp (by decide +kernel) hx hy)

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)], ![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(180743187858773/383328000000000:ℚ), (454335668037727/1149984000000000:ℚ), (76709384192977/574992000000000:ℚ)]]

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


end HlawkaLowerHigh23QuadraticMixedChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(223/1584:ℚ), (173/440:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(223/1600:ℚ), (1557/4000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (3241/7920:ℚ), (3691/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3241/8000:ℚ), (3691/8000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (173/440:ℚ), (1909/3960:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1557/4000:ℚ), (1909/4000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3691/7920:ℚ), (173/440:ℚ), (223/1584:ℚ)], ![(4204919725757197/9199872000000000:ℚ), (1812229937966059/4599936000000000:ℚ), (91366159887379/613324800000000:ℚ)], ![(3691/7920:ℚ), (3241/7920:ℚ), (247/1980:ℚ)], ![(468045949639619/1022208000000000:ℚ), (418093328169569/1022208000000000:ℚ), (34017180547703/255552000000000:ℚ)], ![(1909/3960:ℚ), (173/440:ℚ), (247/1980:ℚ)], ![(180743187858773/383328000000000:ℚ), (454335668037727/1149984000000000:ℚ), (76709384192977/574992000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh23QuadraticMixedChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

