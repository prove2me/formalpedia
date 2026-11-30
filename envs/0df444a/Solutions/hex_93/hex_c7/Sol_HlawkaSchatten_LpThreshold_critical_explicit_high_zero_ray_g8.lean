-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:15:11.501667+00:00
-- url     : https://prove2.me/submissions/faa0c969-ad6e-423f-ab86-bb66ff693ebd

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

namespace HlawkaLowerHigh8QuadraticMixedChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)]⟩,
  ⟨![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(4007337509/8388608000:ℚ), (3755753653/8388608000:ℚ), (312758419/4194304000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)],![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)],![(1002374361/2097152000:ℚ), (3793431041/8388608000:ℚ), (117135903/1677721600:ℚ)]⟩,
  ⟨![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)],![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)],![(4051225827/8388608000:ℚ), (3751702563/8388608000:ℚ), (58567961/838860800:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (13527241/33554432:ℚ) (2369560721782,2369560721808) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (20027191/33554432:ℚ) (4413291253347,4413291253374) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (47081673/33554432:ℚ) (17106105491845,17106105491910) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1927997/8388608:ℚ) (972453906428,972453906446) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2266307/8388608:ℚ) (1256472607124,1256472607144) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (14510909/8388608:ℚ) (23835735281826,23835735281969) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (22625599/33554432:ℚ) (5354685591956,5354685591982) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (10928833/33554432:ℚ) (1689834401665,1689834401688) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (5848383/33554432:ℚ) (627287488746,627287488761) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (39402815/33554432:ℚ) (12900142148223,12900142148248) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-354875/4194304:ℚ), (62905/2097152:ℚ), (-14946741/16777216:ℚ)]

private def mixed_000 : ℚ := (-1360365/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (16532385/33554432:ℚ) (3256564870002,3256564870030) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (244831/33554432:ℚ) (4103172803,4103172806) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (50086817/33554432:ℚ) (18868680891145,18868680891229) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (15777029/33554432:ℚ) (3023908814913,3023908814940) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17777403/33554432:ℚ) (3653743457023,3653743457050) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (49331461/33554432:ℚ) (18419661721424,18419661721503) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (2970133/4194304:ℚ) (5786813269041,5786813269065) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (872981/4194304:ℚ) (831002264911,831002264928) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1224171/4194304:ℚ) (1420148680025,1420148680047) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (5067285/4194304:ℚ) (13494284795572,13494284795602) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(1996291/8388608:ℚ), (404573/8388608:ℚ), (-14967883/16777216:ℚ)]

private def mixed_0010 : ℚ := (418181/2097152:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw16,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (2482471/4194304:ℚ) (4354958531555,4354958531582) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (385319/4194304:ℚ) (227325578406,227325578415) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (663257/4194304:ℚ) (537625435306,537625435319) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5628199/4194304:ℚ) (15937303090470,15937303090523) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (13739969/16777216:ℚ) (7286678962052,7286678962070) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3037247/16777216:ℚ) (666158809541,666158809556) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1157057/16777216:ℚ) (144304475464,144304475471) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (17934273/16777216:ℚ) (11114928272542,11114928272553) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-660035/4194304:ℚ), (-379259/4194304:ℚ), (-15557061/16777216:ℚ)]

private def mixed_00110 : ℚ := (-381739/524288:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw48 := cornerPower qLo qHi (3105167/4194304:ℚ) (6209313860276,6209313860299) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (40561/4194304:ℚ) (6412270156,6412270159) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (5202319/4194304:ℚ) (14068660693400,14068660693435) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (14016123/16777216:ℚ) (7520160590393,7520160590411) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1433211/16777216:ℚ) (202586541309,202586541317) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (2761093/16777216:ℚ) (572745639166,572745639180) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (18210427/16777216:ℚ) (11387412027653,11387412027666) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(428445/1048576:ℚ), (-38439/2097152:ℚ), (-3881553/4194304:ℚ)]

private def mixed_001110 : ℚ := (355193/524288:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw55,pw56,pw57] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw58 := cornerPower qLo qHi (13114625/16777216:ℚ) (6768088685878,6768088685898) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (531713/16777216:ℚ) (42079799765,42079799769) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (1565439/16777216:ℚ) (232999982770,232999982778) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (19406081/16777216:ℚ) (12594997056919,12594997056941) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (30102589/33554432:ℚ) (8419286542121,8419286542134) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (3451843/33554432:ℚ) (271978359239,271978359249) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (742461/33554432:ℚ) (23810373873,23810373877) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (34296893/33554432:ℚ) (10352968421889,10352968421894) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw67.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-525499/2097152:ℚ), (-228443/1048576:ℚ), (-1993503/2097152:ℚ)]

private def mixed_0011110 : ℚ := (-1234737/524288:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw46,pw69,pw70] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw71 := cornerPower qLo qHi (14499053/16777216:ℚ) (7934958631292,7934958631307) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (181011/16777216:ℚ) (7627023776,7627023779) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (18693357/16777216:ℚ) (11869750064333,11869750064349) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw71,pw72,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (30352913/33554432:ℚ) (8530522888669,8530522888681) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (992785/33554432:ℚ) (37736294886,37736294890) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (3201519/33554432:ℚ) (241387111731,241387111740) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (34547217/33554432:ℚ) (10472989294439,10472989294446) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw74,pw75,pw76,pw77]⟩

private def gap6Cap : ℚ := 4*(pw66.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw66 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(595267/1048576:ℚ), (-223515/2097152:ℚ), (-3974091/4194304:ℚ)]

private def mixed_00111110 : ℚ := (448189/262144:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw69,pw46,pw78] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw79 := cornerPower qLo qHi (29587307/33554432:ℚ) (8192012195982,8192012195996) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (227179/33554432:ℚ) (3644276687,3644276690) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (1869973/33554432:ℚ) (102941964089,102941964095) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (35878763/33554432:ℚ) (11119946743974,11119946743985) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw66,pw42,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (31573975/33554432:ℚ) (9080803768052,9080803768061) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1980457/33554432:ℚ) (112747181593,112747181599) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (116695/33554432:ℚ) (1267816601,1267816604) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (33671127/33554432:ℚ) (10055177582647,10055177582651) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw66,pw3,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw88.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_001111110 : Fin 3 → ℚ := ![(-211405/524288:ℚ), (-771701/2097152:ℚ), (-16268145/16777216:ℚ)]

private def mixed_001111110 : ℚ := (-882185/131072:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 2 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw67,pw88,pw90] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw91 := cornerPower qLo qHi (7769249/8388608:ℚ) (8855305254158,8855305254168) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (95071/8388608:ℚ) (8245759171,8245759175) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (8817825/8388608:ℚ) (10823024313229,10823024313237) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw91,pw92,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (31663593/33554432:ℚ) (9121689286958,9121689286967) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (206313/33554432:ℚ) (3128196262,3128196265) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1890839/33554432:ℚ) (104768499971,104768499977) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (33760745/33554432:ℚ) (10097628214204,10097628214208) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw66,![pw94,pw95,pw96,pw97]⟩

private def gap8Cap : ℚ := 4*(pw87.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw87 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_0011111110 : Fin 3 → ℚ := ![(160247/262144:ℚ), (-32763/131072:ℚ), (-16197057/16777216:ℚ)]

private def mixed_0011111110 : ℚ := (179009/65536:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 2 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt14 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw98,pw67,pw99] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def pw100 := cornerPower qLo qHi (33162247/33554432:ℚ) (9815383518871,9815383518875) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (392185/33554432:ℚ) (8658488449,8658488452) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw100,pw101,pw101,pw100]⟩

private def pw102 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_0011111111 : Fin 3 → ℚ := ![(-33731/65536:ℚ), (-225039/524288:ℚ), (-16385031/16777216:ℚ)]

private def mixed_0011111111 : ℚ := (-1001675/65536:ℚ)

private def form_0011111111 : CornerBilinear := cornerBilinearOf 2 shift_0011111111 mixed_0011111111

private theorem check_0011111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111) (cross:=mixed_0011111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111) (ps:=profiles) box_0011111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt16 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw88,pw88,pw103] (by decide +kernel) (gx:=gap8Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_001111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 true check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 false check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 false check_0011110 check_0011111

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

private def box_01000 : RayRectangle := box_0100.half true false

private def pw104 := cornerPower qLo qHi (8512029/16777216:ℚ) (3411398627391,3411398627418) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (12459491/16777216:ℚ) (6240103416032,6240103416054) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (21094941/16777216:ℚ) (14375993398680,14375993398718) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw104,pw105,pw104,pw106]⟩

private def pw107 := cornerPower qLo qHi (26045719/33554432:ℚ) (6693182443424,6693182443445) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (15897321/33554432:ℚ) (3060532799844,3060532799871) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (9268503/33554432:ℚ) (1301420315795,1301420315816) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (34434327/33554432:ℚ) (10418799613186,10418799613192) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw107,pw108,pw109,pw110]⟩

private def gap9Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw112 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(-354875/4194304:ℚ), (850881/4194304:ℚ), (-14946741/16777216:ℚ)]

private def mixed_01000 : ℚ := (76697/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 2 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt20 pt3 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw112,pw32,pw113] (by decide +kernel) (gx:=gap0Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw114 := cornerPower qLo qHi (2566741/4194304:ℚ) (4591584645046,4591584645074) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (3724715/4194304:ℚ) (8284541272045,8284541272059) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (4663893/4194304:ℚ) (11831745497043,11831745497060) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw114,pw115,pw114,pw116]⟩

private def pw117 := cornerPower qLo qHi (29911047/33554432:ℚ) (8334535560062,8334535560075) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (20420601/33554432:ℚ) (4551484975039,4551484975066) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (13133831/33554432:ℚ) (2261268349299,2261268349324) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw117,pw118,pw119,pw117]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw120 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_01001 : Fin 3 → ℚ := ![(-277595/8388608:ℚ), (-13241/2097152:ℚ), (-7034689/8388608:ℚ)]

private def mixed_01001 : ℚ := (-177729/1048576:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 2 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt21 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw68,pw18,pw120] (by decide +kernel) (gx:=gap0Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw121 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (24055361/33554432:ℚ) (5900824112971,5900824112994) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (34664895/33554432:ℚ) (10529587690097,10529587690104) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (32443969/33554432:ℚ) (9480567281318,9480567281324) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw121,![pw122,pw123,pw122,pw124]⟩

private def pw125 := cornerPower qLo qHi (6244717/8388608:ℚ) (6263888837152,6263888837175) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (6338195/8388608:ℚ) (6413152143501,6413152143524) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (4147565/8388608:ℚ) (3274652365933,3274652365960) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (8341869/8388608:ℚ) (9911834302887,9911834302890) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw121,pw7,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (28955801/33554432:ℚ) (7916618588890,7916618588906) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (29764455/33554432:ℚ) (8269887477380,8269887477394) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (20567193/33554432:ℚ) (4603379775865,4603379775892) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw121,pw121,![pw129,pw130,pw131,pw129]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw112.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_010100 : Fin 3 → ℚ := ![(165091/1048576:ℚ), (-1149129/4194304:ℚ), (-5424803/8388608:ℚ)]

private def mixed_010100 : ℚ := (-113875/262144:ℚ)

private def form_010100 : CornerBilinear := cornerBilinearOf 2 shift_010100 mixed_010100

private theorem check_010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010100) (cross:=mixed_010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010100) (ps:=profiles) box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw103,pw31,pw90] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_010101 : RayRectangle := box_01010.half true true

private def pw133 := cornerPower qLo qHi (28096571/33554432:ℚ) (7547529613258,7547529613275) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (39012293/33554432:ℚ) (12698087311953,12698087311976) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw133,pw134,pw133,pw133]⟩

private def pw135 := cornerPower qLo qHi (16231773/16777216:ℚ) (9489635920295,9489635920301) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (17322659/16777216:ℚ) (10520164133109,10520164133116) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (12037469/16777216:ℚ) (5908437348657,5908437348681) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw121,pw0,![pw135,pw136,pw137,pw137]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw112.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101 : Fin 3 → ℚ := ![(-2306531/4194304:ℚ), (1143477/2097152:ℚ), (-21157855/16777216:ℚ)]

private def mixed_010101 : ℚ := (533465/1048576:ℚ)

private def form_010101 : CornerBilinear := cornerBilinearOf 2 shift_010101 mixed_010101

private theorem check_010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101) (cross:=mixed_010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101) (ps:=profiles) box_010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt27 pt26 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw78,pw44,pw89] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def box_0101100 : RayRectangle := box_010110.half false false

private def pw138 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1710587/2097152:ℚ) (7240274008889,7240274008908) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (1435141/2097152:ℚ) (5481515772716,5481515772742) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (924155/2097152:ℚ) (2728572360464,2728572360491) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1972731/2097152:ℚ) (9076118617714,9076118617723) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw138,pw7,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (15583881/16777216:ℚ) (8896332973747,8896332973757) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (13776247/16777216:ℚ) (7317195927167,7317195927186) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (9292425/16777216:ℚ) (3920244500377,3920244500405) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (13486729/16777216:ℚ) (7074968823353,7074968823372) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw138,pw121,![pw143,pw144,pw145,pw146]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw18.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw147 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_0101100 : Fin 3 → ℚ := ![(-325249/1048576:ℚ), (1288749/4194304:ℚ), (-8366843/8388608:ℚ)]

private def mixed_0101100 : ℚ := (178563/524288:ℚ)

private def form_0101100 : CornerBilinear := cornerBilinearOf 2 shift_0101100 mixed_0101100

private theorem check_0101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101100) (cross:=mixed_0101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101100) (ps:=profiles) box_0101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw68,pw18,pw102] (by decide +kernel) (gx:=gap14Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0101101 : RayRectangle := box_010110.half false true

private def box_01011010 : RayRectangle := box_0101101.half true false

private def pw148 := cornerPower qLo qHi (3677237/4194304:ℚ) (8117792827701,8117792827716) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (3138507/4194304:ℚ) (6315313143172,6315313143195) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (2104373/4194304:ℚ) (3351543005016,3351543005044) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw138,pw138,![pw148,pw149,pw150,pw148]⟩

private def pw151 := cornerPower qLo qHi (31653623/33554432:ℚ) (9117137423455,9117137423464) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (22872329/33554432:ℚ) (5447529996333,5447529996358) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (14876407/33554432:ℚ) (2754920560679,2754920560706) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (27459319/33554432:ℚ) (7278015227292,7278015227310) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw7,pw138,![pw151,pw152,pw153,pw154]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01011010 : Fin 3 → ℚ := ![(-1668215/2097152:ℚ), (98643/131072:ℚ), (-21224995/16777216:ℚ)]

private def mixed_01011010 : ℚ := (38241/32768:ℚ)

private def form_01011010 : CornerBilinear := cornerBilinearOf 2 shift_01011010 mixed_01011010

private theorem check_01011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011010) (cross:=mixed_01011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011010) (ps:=profiles) box_01011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt23 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw112,pw32,pw89] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_01011011 : RayRectangle := box_0101101.half true true

private def pw155 := cornerPower qLo qHi (33398283/33554432:ℚ) (9926342596017,9926342596020) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (25321973/33554432:ℚ) (6400805186033,6400805186055) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (16621067/33554432:ℚ) (3284295454575,3284295454602) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (25009675/33554432:ℚ) (6276137714737,6276137714760) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw7,pw121,![pw155,pw156,pw157,pw158]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw18.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw159 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_01011011 : Fin 3 → ℚ := ![(-164605/2097152:ℚ), (93329/524288:ℚ), (-15200135/16777216:ℚ)]

private def mixed_01011011 : ℚ := (2603/131072:ℚ)

private def form_01011011 : CornerBilinear := cornerBilinearOf 2 shift_01011011 mixed_01011011

private theorem check_01011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011011) (cross:=mixed_01011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011011) (ps:=profiles) box_01011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt30 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw44,pw159,pw68] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_0101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101101 :=
  adaptiveCornerCheck_split box_0101101 true check_01011010 check_01011011

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_split box_010110 false check_0101100 check_0101101

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half false false

private def box_01011100 : RayRectangle := box_0101110.half true false

private def pw160 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (30709527/33554432:ℚ) (8689919862947,8689919862958) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (32205033/33554432:ℚ) (9370143277357,9370143277364) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (22320919/33554432:ℚ) (5240849566501,5240849566527) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (26515223/33554432:ℚ) (6885417538394,6885417538414) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw121,pw160,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (32918483/33554432:ℚ) (9701275484920,9701275484925) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (29996077/33554432:ℚ) (8372119453116,8372119453129) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (20335571/33554432:ℚ) (4521483250356,4521483250383) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (24529875/33554432:ℚ) (6086373919299,6086373919322) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw138,pw160,![pw165,pw166,pw167,pw168]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw112.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01011100 : Fin 3 → ℚ := ![(-132839/2097152:ℚ), (22591/131072:ℚ), (-15036175/16777216:ℚ)]

private def mixed_01011100 : ℚ := (3005/262144:ℚ)

private def form_01011100 : CornerBilinear := cornerBilinearOf 2 shift_01011100 mixed_01011100

private theorem check_01011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011100) (cross:=mixed_01011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011100) (ps:=profiles) box_01011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt34 pt30 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw89,pw17,pw132] (by decide +kernel) (gx:=gap14Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_01011101 : RayRectangle := box_0101110.half true true

private theorem check_01011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01011101) (main:=2) ![(494319/1048576:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_split box_0101110 true check_01011100 check_01011101

private def box_0101111 : RayRectangle := box_010111.half false true

private theorem check_0101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0101111) (main:=2) ![(345901/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 false check_0101110 check_0101111

private theorem check_01011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw169 := cornerPower qLo qHi (7764349/8388608:ℚ) (8846454924640,8846454924650) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (2721411/8388608:ℚ) (1679262333430,1679262333453) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (1472893/8388608:ℚ) (634645475990,634645476005) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw169,pw170,pw171,pw169]⟩

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-660035/4194304:ℚ), (114877/1048576:ℚ), (-15557061/16777216:ℚ)]

private def mixed_011000 : ℚ := (-78669/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt21 pt8 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw16,pw172,pw78] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private def pw173 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (28377187/33554432:ℚ) (7667354764114,7667354764131) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (13565853/33554432:ℚ) (2380289794349,2380289794375) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (7405667/33554432:ℚ) (911948374104,911948374121) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (32571491/33554432:ℚ) (9539696639360,9539696639366) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw173,pw15,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (8044375/8388608:ℚ) (9357449631214,9357449631222) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (4538537/8388608:ℚ) (3777227842232,3777227842259) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (2801495/8388608:ℚ) (1758256711747,1758256711771) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (6995799/8388608:ℚ) (7499315448747,7499315448765) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw173,pw7,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw182.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw183 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0110010 : Fin 3 → ℚ := ![(-299331/2097152:ℚ), (147259/1048576:ℚ), (-14989107/16777216:ℚ)]

private def mixed_0110010 : ℚ := (65015/524288:ℚ)

private def form_0110010 : CornerBilinear := cornerBilinearOf 2 shift_0110010 mixed_0110010

private theorem check_0110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110010) (cross:=mixed_0110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110010) (ps:=profiles) box_0110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw18,pw19,pw183] (by decide +kernel) (gx:=gap19Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0110011 : RayRectangle := box_011001.half false true

private def box_01100110 : RayRectangle := box_0110011.half true false

private def pw184 := cornerPower qLo qHi (1903037/2097152:ℚ) (8573181915133,8573181915145) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (980547/2097152:ℚ) (2997135745745,2997135745772) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (592317/2097152:ℚ) (1348141839502,1348141839523) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw173,pw173,![pw184,pw185,pw186,pw184]⟩

private def pw187 := cornerPower qLo qHi (8189637/8388608:ℚ) (9626676394536,9626676394541) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (3344699/8388608:ℚ) (2328479354959,2328479354985) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1898181/8388608:ℚ) (948726079706,948726079724) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (7141061/8388608:ℚ) (7747615828979,7747615828995) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw15,pw173,![pw187,pw188,pw189,pw190]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw191 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_01100110 : Fin 3 → ℚ := ![(-1323563/2097152:ℚ), (568253/1048576:ℚ), (-8859653/8388608:ℚ)]

private def mixed_01100110 : ℚ := (370253/262144:ℚ)

private def form_01100110 : CornerBilinear := cornerBilinearOf 2 shift_01100110 mixed_01100110

private theorem check_01100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100110) (cross:=mixed_01100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100110) (ps:=profiles) box_01100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt39 pt36 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw191,pw56,pw102] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_01100111 : RayRectangle := box_0110011.half true true

private def box_011001110 : RayRectangle := box_01100111.half false false

private def pw192 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (15799557/16777216:ℚ) (9092265840036,9092265840045) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (7269115/16777216:ℚ) (2656322655820,2656322655847) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (4265221/16777216:ℚ) (1141034058316,1141034058335) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (14750981/16777216:ℚ) (8154591184199,8154591184213) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw192,pw173,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (33320891/33554432:ℚ) (9889910375347,9889910375351) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (17010757/33554432:ℚ) (3407175118631,3407175118659) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (10252219/33554432:ℚ) (1527045799656,1527045799678) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (27029435/33554432:ℚ) (7098254022963,7098254022983) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw192,pw7,![pw197,pw198,pw199,pw200]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw56.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw182.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011001110 : Fin 3 → ℚ := ![(-123339/1048576:ℚ), (205515/1048576:ℚ), (-7758071/8388608:ℚ)]

private def mixed_011001110 : ℚ := (7131/131072:ℚ)

private def form_011001110 : CornerBilinear := cornerBilinearOf 2 shift_011001110 mixed_011001110

private theorem check_011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001110) (cross:=mixed_011001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001110) (ps:=profiles) box_011001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt38 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw159,pw45,pw147] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_011001111 : RayRectangle := box_01100111.half false true

private theorem check_011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011001111) (main:=2) ![(14263/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100111 :=
  adaptiveCornerCheck_split box_01100111 false check_011001110 check_011001111

private theorem check_0110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011 :=
  adaptiveCornerCheck_split box_0110011 true check_01100110 check_01100111

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_split box_011001 false check_0110010 check_0110011

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw201 := cornerPower qLo qHi (29091545/33554432:ℚ) (7975521730683,7975521730698) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (8657191/33554432:ℚ) (1168022017025,1168022017045) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (3925721/33554432:ℚ) (333490650740,333490650751) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (33285849/33554432:ℚ) (9873430648734,9873430648738) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (15905489/16777216:ℚ) (9189076552160,9189076552168) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (2968879/16777216:ℚ) (642549038693,642549038708) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (1225425/16777216:ℚ) (158050566633,158050566640) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw205,pw206,pw207,pw205]⟩

private def gap24Cap : ℚ := 4*(pw66.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw66 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101000 : Fin 3 → ℚ := ![(-525499/2097152:ℚ), (291981/2097152:ℚ), (-1993503/2097152:ℚ)]

private def mixed_01101000 : ℚ := (-48391/131072:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt43 pt12 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw172,pw67,pw99] (by decide +kernel) (gx:=gap5Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def box_011010010 : RayRectangle := box_01101001.half false false

private def pw208 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (15290649/16777216:ℚ) (8632479540453,8632479540464) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (3583719/16777216:ℚ) (865891374440,865891374457) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (1659161/16777216:ℚ) (255493565189,255493565198) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (16339225/16777216:ℚ) (9589395906207,9589395906213) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw208,pw42,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (8060315/8388608:ℚ) (9386854825580,9386854825587) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (2425445/8388608:ℚ) (1399155984399,1399155984420) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (1244571/8388608:ℚ) (485946849606,485946849618) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (7536027/8388608:ℚ) (8437699028797,8437699028810) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw208,pw15,![pw213,pw214,pw215,pw216]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw46.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw67.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010010 : Fin 3 → ℚ := ![(-373533/524288:ℚ), (1354857/2097152:ℚ), (-8765523/8388608:ℚ)]

private def mixed_011010010 : ℚ := (305889/131072:ℚ)

private def form_011010010 : CornerBilinear := cornerBilinearOf 2 shift_011010010 mixed_011010010

private theorem check_011010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010010) (cross:=mixed_011010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010010) (ps:=profiles) box_011010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt36 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw45,pw46,pw102] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_011010011 : RayRectangle := box_01101001.half false true

private def box_0110100110 : RayRectangle := box_011010011.half true false

private def pw217 := cornerPower qLo qHi (490733/524288:ℚ) (9004767431533,9004767431542) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (131859/524288:ℚ) (1121703713643,1121703713662) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (64749/524288:ℚ) (363345805729,363345805740) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw208,pw208,![pw217,pw218,pw219,pw217]⟩

private def pw220 := cornerPower qLo qHi (32619117/33554432:ℚ) (9561814630505,9561814630511) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (7226771/33554432:ℚ) (877279803273,877279803290) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (3258989/33554432:ℚ) (248290889324,248290889334) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (30521965/33554432:ℚ) (8605948861792,8605948861804) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw42,pw208,![pw220,pw221,pw222,pw223]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw67.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw67.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100110 : Fin 3 → ℚ := ![(-108027/524288:ℚ), (275387/1048576:ℚ), (-1993343/2097152:ℚ)]

private def mixed_0110100110 : ℚ := (17475/65536:ℚ)

private def form_0110100110 : CornerBilinear := cornerBilinearOf 2 shift_0110100110 mixed_0110100110

private theorem check_0110100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100110) (cross:=mixed_0110100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100110) (ps:=profiles) box_0110100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt44 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw172,pw67,pw102] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_0110100111 : RayRectangle := box_011010011.half true true

private def pw224 := cornerPower qLo qHi (33440441/33554432:ℚ) (9946209234641,9946209234645) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (8502599/33554432:ℚ) (1135136841315,1135136841334) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (4080313/33554432:ℚ) (354543803955,354543803966) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (29246137/33554432:ℚ) (8042799611492,8042799611507) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw224,pw225,pw226,pw227]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw46.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw228 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_0110100111 : Fin 3 → ℚ := ![(-202701/1048576:ℚ), (63325/262144:ℚ), (-15880483/16777216:ℚ)]

private def mixed_0110100111 : ℚ := (407/2048:ℚ)

private def form_0110100111 : CornerBilinear := cornerBilinearOf 2 shift_0110100111 mixed_0110100111

private theorem check_0110100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100111) (cross:=mixed_0110100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100111) (ps:=profiles) box_0110100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt46 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw56,pw228,pw147] (by decide +kernel) (gx:=gap27Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_011010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010011 :=
  adaptiveCornerCheck_split box_011010011 true check_0110100110 check_0110100111

private theorem check_01101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_split box_01101001 false check_011010010 check_011010011

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def box_0110101000 : RayRectangle := box_011010100.half true false

private def pw229 := cornerPower qLo qHi (30820055/33554432:ℚ) (8739543735601,8739543735612) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (4831529/33554432:ℚ) (463438446612,463438446625) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (1459927/33554432:ℚ) (69534819517,69534819522) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (32917207/33554432:ℚ) (9700679474619,9700679474624) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw42,pw66,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (32329111/33554432:ℚ) (9427426192542,9427426192548) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (3322473/33554432:ℚ) (256000313145,256000313154) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (871831/33554432:ℚ) (30713624981,30713624986) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw233,pw234,pw235,pw233]⟩

private def gap30Cap : ℚ := 4*(pw87.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw87 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101000 : Fin 3 → ℚ := ![(-211405/524288:ℚ), (127885/524288:ℚ), (-16268145/16777216:ℚ)]

private def mixed_0110101000 : ℚ := (-18835/32768:ℚ)

private def form_0110101000 : CornerBilinear := cornerBilinearOf 2 shift_0110101000 mixed_0110101000

private theorem check_0110101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101000) (cross:=mixed_0110101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101000) (ps:=profiles) box_0110101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt50 pt16 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw228,pw88,pw183] (by decide +kernel) (gx:=gap7Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_0110101001 : RayRectangle := box_011010100.half true true

private def pw236 := cornerPower qLo qHi (33073753/33554432:ℚ) (9773901783106,9773901783111) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (4674983/33554432:ℚ) (439865476488,439865476500) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (1616473/33554432:ℚ) (81717828265,81717828271) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (30976601/33554432:ℚ) (8810006646688,8810006646699) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw66,pw42,![pw236,pw237,pw238,pw239]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw88.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101001 : Fin 3 → ℚ := ![(-706761/1048576:ℚ), (550215/1048576:ℚ), (-8281295/8388608:ℚ)]

private def mixed_0110101001 : ℚ := (246281/65536:ℚ)

private def form_0110101001 : CornerBilinear := cornerBilinearOf 2 shift_0110101001 mixed_0110101001

private theorem check_0110101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101001) (cross:=mixed_0110101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101001) (ps:=profiles) box_0110101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt44 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw46,pw69,pw102] (by decide +kernel) (gx:=gap7Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_split box_011010100 true check_0110101000 check_0110101001

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def box_011010101000 : RayRectangle := box_01101010100.half true false

private def pw240 := cornerPower qLo qHi (31965473/33554432:ℚ) (9259910969288,9259910969296) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2637535/33554432:ℚ) (177552600900,177552600908) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (508193/33554432:ℚ) (13055999226,13055999230) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (33014049/33554432:ℚ) (9745952060948,9745952060953) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw66,pw87,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower qLo qHi (8117617/8388608:ℚ) (9492843158846,9492843158853) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (270991/8388608:ℚ) (43375138511,43375138515) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (8847/8388608:ℚ) (191308752,191308755) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (8379761/8388608:ℚ) (9983289435763,9983289435766) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw87,pw3,![pw244,pw245,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (16353843/16777216:ℚ) (9602997204273,9602997204279) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (947661/16777216:ℚ) (105162471521,105162471527) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (100915/16777216:ℚ) (3021148446,3021148450) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw87,pw87,![pw248,pw249,pw250,pw248]⟩

private def pw251 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw98.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := 4*(pw251.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw251 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101000 : Fin 3 → ℚ := ![(-372205/524288:ℚ), (220675/262144:ℚ), (-16589745/16777216:ℚ)]

private def mixed_011010101000 : ℚ := (19285/2048:ℚ)

private def form_011010101000 : CornerBilinear := cornerBilinearOf 2 shift_011010101000 mixed_011010101000

private theorem check_011010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101000) (cross:=mixed_011010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101000) (ps:=profiles) box_011010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw69,pw98,pw183] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_011010101001 : RayRectangle := box_01101010100.half true true

private def pw252 := cornerPower qLo qHi (33015365/33554432:ℚ) (9746567812370,9746567812375) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (2636219/33554432:ℚ) (177412209566,177412209574) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (509509/33554432:ℚ) (13109626412,13109626416) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (31966789/33554432:ℚ) (9260515204161,9260515204168) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw87,pw66,![pw252,pw253,pw254,pw255]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw98.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101001 : Fin 3 → ℚ := ![(-68471/131072:ℚ), (34071/65536:ℚ), (-16420963/16777216:ℚ)]

private def mixed_011010101001 : ℚ := (55959/16384:ℚ)

private def form_011010101001 : CornerBilinear := cornerBilinearOf 2 shift_011010101001 mixed_011010101001

private theorem check_011010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101001) (cross:=mixed_011010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101001) (ps:=profiles) box_011010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt51 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw67,pw98,pw102] (by decide +kernel) (gx:=gap32Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_split box_01101010100 true check_011010101000 check_011010101001

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def box_0110101010100 : RayRectangle := box_011010101010.half false false

private def pw256 := cornerPower qLo qHi (32851319/33554432:ℚ) (9669922041008,9669922041013) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (703113/33554432:ℚ) (21841587475,21841587479) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (178825/33554432:ℚ) (2493850528,2493850531) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (33375607/33554432:ℚ) (9915662766995,9915662766999) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw251,pw3,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (33101571/33554432:ℚ) (9786934537122,9786934537127) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (1501437/33554432:ℚ) (72694372680,72694372686) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (71427/33554432:ℚ) (582315746,582315749) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (32577283/33554432:ℚ) (9542385492338,9542385492344) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw251,pw87,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw265 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw265.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010100 : Fin 3 → ℚ := ![(-118707/262144:ℚ), (130501/262144:ℚ), (-8227477/8388608:ℚ)]

private def mixed_0110101010100 : ℚ := (-6517/4096:ℚ)

private def form_0110101010100 : CornerBilinear := cornerBilinearOf 2 shift_0110101010100 mixed_0110101010100

private theorem check_0110101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010100) (cross:=mixed_0110101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010100) (ps:=profiles) box_0110101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw88,pw98,pw102] (by decide +kernel) (gx:=gap35Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_0110101010101 : RayRectangle := box_011010101010.half false true

private def box_01101010101010 : RayRectangle := box_0110101010101.half true false

private def box_011010101010100 : RayRectangle := box_01101010101010.half false false

private def pw266 := cornerPower qLo qHi (8257471/8388608:ℚ) (9753362150492,9753362150497) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (262209/8388608:ℚ) (41168437381,41168437385) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (65/8388608:ℚ) (79360,79363) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw251,pw251,![pw266,pw267,pw268,pw266]⟩

private def pw269 := cornerPower qLo qHi (33012617/33554432:ℚ) (9745282049877,9745282049882) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (541815/33554432:ℚ) (14451319074,14451319077) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (279671/33554432:ℚ) (5066412791,5066412794) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (33274761/33554432:ℚ) (9868218241571,9868218241575) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw264,pw3,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (2078617/2097152:ℚ) (9860280768833,9860280768837) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (51303/2097152:ℚ) (27916007171,27916007175) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (2151/2097152:ℚ) (183047468,183047471) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (2062233/2097152:ℚ) (9737381225769,9737381225773) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw264,pw251,![pw273,pw274,pw275,pw276]⟩

private def pw277 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw278 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw278.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := 4*(pw264.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw264 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010100 : Fin 3 → ℚ := ![(-15113/65536:ℚ), (-49801/262144:ℚ), (-16396699/16777216:ℚ)]

private def mixed_011010101010100 : ℚ := (-33345/1024:ℚ)

private def form_011010101010100 : CornerBilinear := cornerBilinearOf 2 shift_011010101010100 mixed_011010101010100

private theorem check_011010101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010100) (cross:=mixed_011010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010100) (ps:=profiles) box_011010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw88,pw98,pw102] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_011010101010101 : RayRectangle := box_01101010101010.half false true

private def box_0110101010101010 : RayRectangle := box_011010101010101.half true false

private def pw279 := cornerPower qLo qHi (16578151/16777216:ℚ) (9812594757194,9812594757198) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (330137/16777216:ℚ) (19770299450,19770299454) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (67993/16777216:ℚ) (1615713803,1615713806) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw264,pw264,![pw279,pw280,pw281,pw279]⟩

private def pw282 := cornerPower qLo qHi (260635/262144:ℚ) (9908917295768,9908917295771) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (3557/262144:ℚ) (10968624730,10968624734) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (1509/262144:ℚ) (2817868105,2817868108) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (258587/262144:ℚ) (9785793481828,9785793481832) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw3,pw264,![pw282,pw283,pw284,pw285]⟩

private def gap38Cap : ℚ := 4*(pw277.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw277 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := 4*(pw277.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw277 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010101010 : Fin 3 → ℚ := ![(-9279/65536:ℚ), (-67961/131072:ℚ), (-16385031/16777216:ℚ)]

private def mixed_0110101010101010 : ℚ := (-13837/256:ℚ)

private def form_0110101010101010 : CornerBilinear := cornerBilinearOf 2 shift_0110101010101010 mixed_0110101010101010

private theorem check_0110101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010101010) (cross:=mixed_0110101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010101010) (ps:=profiles) box_0110101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt19 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_0110101010101011 : RayRectangle := box_011010101010101.half true true

private def pw286 := cornerPower qLo qHi (33452169/33554432:ℚ) (9951738571998,9951738572001) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (626551/33554432:ℚ) (18193958000,18193958004) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (102263/33554432:ℚ) (1028453449,1028453453) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (32927881/33554432:ℚ) (9705665638543,9705665638548) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw3,pw251,![pw286,pw287,pw288,pw289]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw278.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010101011 : Fin 3 → ℚ := ![(-84587/131072:ℚ), (40183/131072:ℚ), (-16493175/16777216:ℚ)]

private def mixed_0110101010101011 : ℚ := (10681/1024:ℚ)

private def form_0110101010101011 : CornerBilinear := cornerBilinearOf 2 shift_0110101010101011 mixed_0110101010101011

private theorem check_0110101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010101011) (cross:=mixed_0110101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010101011) (ps:=profiles) box_0110101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt61 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap38Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_011010101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010101 :=
  adaptiveCornerCheck_split box_011010101010101 true check_0110101010101010 check_0110101010101011

private theorem check_01101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101010 :=
  adaptiveCornerCheck_split box_01101010101010 false check_011010101010100 check_011010101010101

private def box_01101010101011 : RayRectangle := box_0110101010101.half true true

private def box_011010101010110 : RayRectangle := box_01101010101011.half false false

private def pw290 := cornerPower qLo qHi (16657457/16777216:ℚ) (9887098764493,9887098764497) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (644047/16777216:ℚ) (57017266363,57017266368) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (11313/16777216:ℚ) (94158312,94158315) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (16264241/16777216:ℚ) (9519739078100,9519739078106) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw264,pw87,![pw290,pw291,pw292,pw293]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw265.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010110 : Fin 3 → ℚ := ![(-111561/131072:ℚ), (219747/262144:ℚ), (-16666247/16777216:ℚ)]

private def mixed_011010101010110 : ℚ := (14645/2048:ℚ)

private def form_011010101010110 : CornerBilinear := cornerBilinearOf 2 shift_011010101010110 mixed_011010101010110

private theorem check_011010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010110) (cross:=mixed_011010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010110) (ps:=profiles) box_011010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt58 pt61 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw88,pw98,pw102] (by decide +kernel) (gx:=gap36Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_011010101010111 : RayRectangle := box_01101010101011.half false true

private def box_0110101010101110 : RayRectangle := box_011010101010111.half false false

private def pw294 := cornerPower qLo qHi (16679235/16777216:ℚ) (9907594483815,9907594483819) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (360125/16777216:ℚ) (22691330360,22691330364) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (32445/16777216:ℚ) (500138111,500138114) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (16482627/16777216:ℚ) (9723131202707,9723131202712) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw277,pw251,![pw294,pw295,pw296,pw297]⟩

private def pw298 := cornerPower qLo qHi (16714673/16777216:ℚ) (9940979378475,9940979378478) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (586831/16777216:ℚ) (49200186894,49200186899) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (2993/16777216:ℚ) (11444284,11444287) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (16255921/16777216:ℚ) (9512021721404,9512021721411) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw277,pw87,![pw298,pw299,pw300,pw301]⟩

private def pw302 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw303 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw303.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw303 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010101110 : Fin 3 → ℚ := ![(-5307/16384:ℚ), (88717/131072:ℚ), (-8298571/8388608:ℚ)]

private def mixed_0110101010101110 : ℚ := (-6917/512:ℚ)

private def form_0110101010101110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010101110 mixed_0110101010101110

private theorem check_0110101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010101110) (cross:=mixed_0110101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010101110) (ps:=profiles) box_0110101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw88,pw98,pw102] (by decide +kernel) (gx:=gap42Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_0110101010101111 : RayRectangle := box_011010101010111.half false true

private theorem check_0110101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110101010101111) (main:=2) ![(0:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(81/524288:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010111 :=
  adaptiveCornerCheck_split box_011010101010111 false check_0110101010101110 check_0110101010101111

private theorem check_01101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011 :=
  adaptiveCornerCheck_split box_01101010101011 false check_011010101010110 check_011010101010111

private theorem check_0110101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101 :=
  adaptiveCornerCheck_split box_0110101010101 true check_01101010101010 check_01101010101011

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_split box_011010101010 false check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def box_0110101010110 : RayRectangle := box_011010101011.half false false

private def pw304 := cornerPower qLo qHi (16686347/16777216:ℚ) (9914291124396,9914291124400) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (1139445/16777216:ℚ) (140838617016,140838617023) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (171275/16777216:ℚ) (6987126066,6987126070) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (15899915/16777216:ℚ) (9183973073762,9183973073771) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw251,pw66,![pw304,pw305,pw306,pw307]⟩

private def shift_0110101010110 : Fin 3 → ℚ := ![(-168297/262144:ℚ), (289721/524288:ℚ), (-16483673/16777216:ℚ)]

private def mixed_0110101010110 : ℚ := (9139/2048:ℚ)

private def form_0110101010110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010110 mixed_0110101010110

private theorem check_0110101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010110) (cross:=mixed_0110101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010110) (ps:=profiles) box_0110101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt58 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw69,pw98,pw102] (by decide +kernel) (gx:=gap35Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_0110101010111 : RayRectangle := box_011010101011.half false true

private theorem check_0110101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110101010111) (main:=2) ![(0:ℚ), (1/256:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_split box_011010101011 false check_0110101010110 check_0110101010111

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def box_011010101100 : RayRectangle := box_01101010110.half true false

private def pw308 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (4086893/4194304:ℚ) (9597161489496,9597161489502) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (500627/4194304:ℚ) (344230053188,344230053199) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (154733/4194304:ℚ) (53533638223,53533638228) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (3955821/4194304:ℚ) (9113916927395,9113916927403) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw66,pw308,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (33359193/33554432:ℚ) (9907934830983,9907934830987) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (3340967/33554432:ℚ) (258262533033,258262533043) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (853337/33554432:ℚ) (29687411568,29687411572) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (31262041/33554432:ℚ) (8939022690125,8939022690135) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw87,pw308,![pw313,pw314,pw315,pw316]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw88.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101100 : Fin 3 → ℚ := ![(-25797/65536:ℚ), (202665/524288:ℚ), (-16281157/16777216:ℚ)]

private def mixed_011010101100 : ℚ := (22205/16384:ℚ)

private def form_011010101100 : CornerBilinear := cornerBilinearOf 2 shift_011010101100 mixed_011010101100

private theorem check_011010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101100) (cross:=mixed_011010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101100) (ps:=profiles) box_011010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt69 pt56 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw67,pw88,pw89] (by decide +kernel) (gx:=gap32Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_011010101101 : RayRectangle := box_01101010110.half true true

private theorem check_011010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011010101101) (main:=2) ![(1/256:ℚ), (11877/524288:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_split box_01101010110 true check_011010101100 check_011010101101

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01101010111) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def box_0110101100 : RayRectangle := box_011010110.half true false

private def box_01101011000 : RayRectangle := box_0110101100.half false false

private def pw317 := cornerPower qLo qHi (32437361/33554432:ℚ) (9477506984857,9477506984864) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (5311375/33554432:ℚ) (538479880588,538479880602) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (2028657/33554432:ℚ) (117127206401,117127206408) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (31388785/33554432:ℚ) (8996531383631,8996531383640) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw308,pw42,![pw317,pw318,pw319,pw320]⟩

private def pw321 := cornerPower qLo qHi (8308453/8388608:ℚ) (9848977149425,9848977149429) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (1653019/8388608:ℚ) (761988374632,761988374648) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (706277/8388608:ℚ) (197978160603,197978160611) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (7522021/8388608:ℚ) (8412857489930,8412857489943) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw308,pw208,![pw321,pw322,pw323,pw324]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw69.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101011000 : Fin 3 → ℚ := ![(-125471/524288:ℚ), (287189/1048576:ℚ), (-2002065/2097152:ℚ)]

private def mixed_01101011000 : ℚ := (1461/4096:ℚ)

private def form_01101011000 : CornerBilinear := cornerBilinearOf 2 shift_01101011000 mixed_01101011000

private theorem check_01101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101011000) (cross:=mixed_01101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101011000) (ps:=profiles) box_01101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt48 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw55,pw67,pw89] (by decide +kernel) (gx:=gap44Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_01101011001 : RayRectangle := box_0110101100.half false true

private theorem check_01101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01101011001) (main:=2) ![(97/8192:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (74049/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_split box_0110101100 false check_01101011000 check_01101011001

private def box_0110101101 : RayRectangle := box_011010110.half true true

private theorem check_0110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110101101) (main:=2) ![(97/8192:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_split box_011010110 true check_0110101100 check_0110101101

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

private def box_01101100 : RayRectangle := box_0110110.half true false

private def box_011011000 : RayRectangle := box_01101100.half false false

private def box_0110110000 : RayRectangle := box_011011000.half true false

private def pw325 := cornerPower qLo qHi (3988267/4194304:ℚ) (9232681803435,9232681803443) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (1516757/4194304:ℚ) (1994584725309,1994584725334) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (842539/4194304:ℚ) (785543720486,785543720502) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (3726123/4194304:ℚ) (8289505424101,8289505424114) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw15,pw192,![pw325,pw326,pw327,pw328]⟩

private def pw329 := cornerPower qLo qHi (8270525/8388608:ℚ) (9777811685826,9777811685830) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (2739523/8388608:ℚ) (1697010504258,1697010504281) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (1454781/8388608:ℚ) (622320731920,622320731935) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (7221949/8388608:ℚ) (7887169934728,7887169934744) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw208,pw192,![pw329,pw330,pw331,pw332]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw43.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110110000 : Fin 3 → ℚ := ![(-20861/131072:ℚ), (57859/262144:ℚ), (-3936769/4194304:ℚ)]

private def mixed_0110110000 : ℚ := (1975/16384:ℚ)

private def form_0110110000 : CornerBilinear := cornerBilinearOf 2 shift_0110110000 mixed_0110110000

private theorem check_0110110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110110000) (cross:=mixed_0110110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110110000) (ps:=profiles) box_0110110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt73 pt46 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw182,pw55,pw147] (by decide +kernel) (gx:=gap25Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_0110110001 : RayRectangle := box_011011000.half true true

private theorem check_0110110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110110001) (main:=2) ![(72011/1048576:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_split box_011011000 true check_0110110000 check_0110110001

private def box_011011001 : RayRectangle := box_01101100.half false true

private theorem check_011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011011001) (main:=2) ![(4705/131072:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_split box_01101100 false check_011011000 check_011011001

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01101101) (main:=2) ![(4705/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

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

private def box_0111000 : RayRectangle := box_011100.half false false

private def box_01110000 : RayRectangle := box_0111000.half true false

private def box_011100000 : RayRectangle := box_01110000.half false false

private def pw333 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (31041035/33554432:ℚ) (8839069658678,8839069658688) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (19290613/33554432:ℚ) (4158808203183,4158808203210) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (12166667/33554432:ℚ) (2003087696800,2003087696824) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (28943883/33554432:ℚ) (7911454731698,7911454731713) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw333,pw7,![pw334,pw335,pw336,pw337]⟩

private def pw338 := cornerPower qLo qHi (32779575/33554432:ℚ) (9636471960961,9636471960966) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (21746377/33554432:ℚ) (5028653853393,5028653853420) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (13905207/33554432:ℚ) (2475352423652,2475352423678) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (26488119/33554432:ℚ) (6874265416793,6874265416814) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw333,pw138,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw342.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw342 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011100000 : Fin 3 → ℚ := ![(-24389/262144:ℚ), (24179/131072:ℚ), (-15332583/16777216:ℚ)]

private def mixed_011100000 : ℚ := (1009/32768:ℚ)

private def form_011100000 : CornerBilinear := cornerBilinearOf 2 shift_011100000 mixed_011100000

private theorem check_011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100000) (cross:=mixed_011100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100000) (ps:=profiles) box_011100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt32 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw17,pw191,pw68] (by decide +kernel) (gx:=gap46Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_011100001 : RayRectangle := box_01110000.half false true

private theorem check_011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011100001) (main:=2) ![(109149/524288:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(283237/1048576:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110000 :=
  adaptiveCornerCheck_split box_01110000 false check_011100000 check_011100001

private def box_01110001 : RayRectangle := box_0111000.half true true

private theorem check_01110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_01110001) (main:=2) ![(109149/524288:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_split box_0111000 true check_01110000 check_01110001

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0111001) (main:=2) ![(14263/131072:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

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

private def pw343 := cornerPower qLo qHi (19835663/33554432:ℚ) (4346583590640,4346583590668) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (22107377/33554432:ℚ) (5161604290586,5161604290612) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (45001487/33554432:ℚ) (15923781944105,15923781944158) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw343,pw343,pw344,pw345]⟩

private def pw346 := cornerPower qLo qHi (27751193/33554432:ℚ) (7401009163686,7401009163704) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (10973977/33554432:ℚ) (1700911180070,1700911180093) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (14191847/33554432:ℚ) (2556713853286,2556713853312) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (36139801/33554432:ℚ) (11248448844304,11248448844316) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw346,pw347,pw348,pw349]⟩

private def pw350 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(34085/524288:ℚ), (404573/8388608:ℚ), (-14967883/16777216:ℚ)]

private def mixed_10000 : ℚ := (68505/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw350,pw17,pw47] (by decide +kernel) (gx:=gap9Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw351 := cornerPower qLo qHi (5976593/8388608:ℚ) (5843003076901,5843003076926) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (6606319/8388608:ℚ) (6848433923515,6848433923535) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (10170897/8388608:ℚ) (13571029411313,13571029411344) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw351,pw351,pw352,pw353]⟩

private def pw354 := cornerPower qLo qHi (32208957/33554432:ℚ) (9371952891367,9371952891374) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (15431741/33554432:ℚ) (2919689908807,2919689908834) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (18122691/33554432:ℚ) (3766859402826,3766859402854) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw354,pw355,pw356,pw354]⟩

private def pw357 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-650515/4194304:ℚ), (860133/8388608:ℚ), (-877793/1048576:ℚ)]

private def mixed_10001 : ℚ := (-387055/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw31,pw357,pw57] (by decide +kernel) (gx:=gap10Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def pw358 := cornerPower qLo qHi (25749373/33554432:ℚ) (6572882779319,6572882779340) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (8972157/33554432:ℚ) (1236088123380,1236088123400) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (11999363/33554432:ℚ) (1959606640271,1959606640295) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (38332285/33554432:ℚ) (12349071828483,12349071828504) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (7483803/8388608:ℚ) (8345210321482,8345210321495) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (1192347/8388608:ℚ) (454026813850,454026813863) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (1953381/8388608:ℚ) (992824696536,992824696555) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (8532379/8388608:ℚ) (10273002653140,10273002653145) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(279529/2097152:ℚ), (-38439/2097152:ℚ), (-3881553/4194304:ℚ)]

private def mixed_1001000 : ℚ := (85343/524288:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 2 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw172,pw182,pw366] (by decide +kernel) (gx:=gap24Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half false true

private def pw367 := cornerPower qLo qHi (16102869/16777216:ℚ) (9370468389636,9370468389643) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (3519957/16777216:ℚ) (841600740543,841600740560) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (4868651/16777216:ℚ) (1407284209276,1407284209298) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw367,pw368,pw369,pw367]⟩

private def pw370 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_1001001 : Fin 3 → ℚ := ![(-13815/65536:ℚ), (277171/4194304:ℚ), (-14804603/16777216:ℚ)]

private def mixed_1001001 : ℚ := (-134353/262144:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 2 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt82 pt78 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw45,pw342,pw370] (by decide +kernel) (gx:=gap26Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw371 := cornerPower qLo qHi (32372867/33554432:ℚ) (9447657681092,9447657681098) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (3012739/33554432:ℚ) (219219744928,219219744937) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (5375869/33554432:ℚ) (548879990029,548879990043) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw371,pw372,pw373,pw371]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(-19895/1048576:ℚ), (-223515/2097152:ℚ), (-3974091/4194304:ℚ)]

private def mixed_10010100 : ℚ := (-29247/65536:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt82 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw228,pw43,pw99] (by decide +kernel) (gx:=gap24Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw374 := cornerPower qLo qHi (31220579/33554432:ℚ) (8920239324194,8920239324203) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (1860451/33554432:ℚ) (102112387408,102112387414) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (4431005/33554432:ℚ) (404041005770,404041005782) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (33317731/33554432:ℚ) (9888423858698,9888423858702) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw66,pw42,![pw374,pw375,pw376,pw377]⟩

private def pw378 := cornerPower qLo qHi (4073883/4194304:ℚ) (9548784248315,9548784248321) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (141723/4194304:ℚ) (46577068903,46577068907) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (382565/4194304:ℚ) (224755768014,224755768023) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw66,pw66,![pw378,pw379,pw380,pw378]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(15325/262144:ℚ), (-32763/131072:ℚ), (-16197057/16777216:ℚ)]

private def mixed_1001010100 : ℚ := (-59805/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt18 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw88,pw228,pw183] (by decide +kernel) (gx:=gap30Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw381 := cornerPower qLo qHi (4061713/4194304:ℚ) (9503612248594,9503612248600) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (1519/4194304:ℚ) (35154599,35154602) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (132591/4194304:ℚ) (41910714864,41910714869) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (4192785/4194304:ℚ) (9994260542375,9994260542378) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw3,pw87,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (32139163/33554432:ℚ) (9339785555154,9339785555161) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (681883/33554432:ℚ) (20805588530,20805588534) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (2463845/33554432:ℚ) (159380858982,159380858989) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (33187739/33554432:ℚ) (9827344969364,9827344969368) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw87,pw66,![pw385,pw386,pw387,pw388]⟩

private def pw389 := cornerPower qLo qHi (32813607/33554432:ℚ) (9652333781975,9652333781980) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (307751/33554432:ℚ) (5896020607,5896020610) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (1789401/33554432:ℚ) (96001015265,96001015271) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw87,pw87,![pw389,pw390,pw391,pw389]⟩

private def shift_100101010100 : Fin 3 → ℚ := ![(90013/131072:ℚ), (-305823/524288:ℚ), (-16546599/16777216:ℚ)]

private def mixed_100101010100 : ℚ := (155667/16384:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 2 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw69,pw183] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def box_10010101010100 : RayRectangle := box_1001010101010.half true false

private def pw392 := cornerPower qLo qHi (8217841/8388608:ℚ) (9679275509898,9679275509903) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (39695/8388608:ℚ) (2065546350,2065546353) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (170767/8388608:ℚ) (20862924626,20862924630) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (8348913/8388608:ℚ) (9925103243215,9925103243218) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw3,pw251,![pw392,pw393,pw394,pw395]⟩

private def pw396 := cornerPower qLo qHi (32634329/33554432:ℚ) (9568883218314,9568883218320) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (128473/33554432:ℚ) (1476535393,1476535396) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (1444391/33554432:ℚ) (68365660585,68365660590) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (33158617/33554432:ℚ) (9813680674195,9813680674199) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw251,pw87,![pw396,pw397,pw398,pw399]⟩

private def pw400 := cornerPower qLo qHi (16521047/16777216:ℚ) (9759077317269,9759077317274) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (5975/16777216:ℚ) (34232912,34232915) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (518313/16777216:ℚ) (40411416611,40411416616) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw251,pw251,![pw400,pw401,pw402,pw400]⟩

private def shift_10010101010100 : Fin 3 → ℚ := ![(61309/262144:ℚ), (-28879/65536:ℚ), (-64343/65536:ℚ)]

private def mixed_10010101010100 : ℚ := (-30105/4096:ℚ)

private def form_10010101010100 : CornerBilinear := cornerBilinearOf 2 shift_10010101010100 mixed_10010101010100

private theorem check_10010101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010100) (cross:=mixed_10010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010100) (ps:=profiles) box_10010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt90 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw88,pw102] (by decide +kernel) (gx:=gap37Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_10010101010101 : RayRectangle := box_1001010101010.half true true

private def box_100101010101010 : RayRectangle := box_10010101010101.half false false

private def pw403 := cornerPower qLo qHi (16478781/16777216:ℚ) (9719535544967,9719535544972) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (36291/16777216:ℚ) (597310582,597310585) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (429507/16777216:ℚ) (30001052758,30001052763) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (16609853/16777216:ℚ) (9842352240366,9842352240371) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw264,pw251,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower qLo qHi (33371925/33554432:ℚ) (9913929037502,9913929037506) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (182507/33554432:ℚ) (2575724369,2575724372) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (444651/33554432:ℚ) (10564948480,10564948484) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (33109781/33554432:ℚ) (9790782153182,9790782153186) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw264,pw3,![pw407,pw408,pw409,pw410]⟩

private def gap47Cap : ℚ := 4*(pw264.cert.values.hi)

private theorem gap47 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_uniform pw264 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101010 : Fin 3 → ℚ := ![(-39303/65536:ℚ), (-28739/262144:ℚ), (-16385031/16777216:ℚ)]

private def mixed_100101010101010 : ℚ := (-15435/256:ℚ)

private def form_100101010101010 : CornerBilinear := cornerBilinearOf 2 shift_100101010101010 mixed_100101010101010

private theorem check_100101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101010) (cross:=mixed_100101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101010) (ps:=profiles) box_100101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt19 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap39Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_100101010101011 : RayRectangle := box_10010101010101.half false true

private def pw411 := cornerPower qLo qHi (261491/262144:ℚ) (9960547401537,9960547401540) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (653/262144:ℚ) (747049276,747049279) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (4749/262144:ℚ) (17341792437,17341792441) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (257395/262144:ℚ) (9714393466975,9714393466980) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw251,pw3,![pw411,pw412,pw413,pw414]⟩

private def shift_100101010101011 : Fin 3 → ℚ := ![(32149/131072:ℚ), (-34457/65536:ℚ), (-8247893/8388608:ℚ)]

private def mixed_100101010101011 : ℚ := (-14391/2048:ℚ)

private def form_100101010101011 : CornerBilinear := cornerBilinearOf 2 shift_100101010101011 mixed_100101010101011

private theorem check_100101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101011) (cross:=mixed_100101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101011) (ps:=profiles) box_100101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt94 pt92 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap40Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_10010101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010101 :=
  adaptiveCornerCheck_split box_10010101010101 false check_100101010101010 check_100101010101011

private theorem check_1001010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_split box_1001010101010 true check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private def box_10010101010110 : RayRectangle := box_1001010101011.half true false

private def pw415 := cornerPower qLo qHi (1036407/1048576:ℚ) (9816686292119,9816686292123) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (4215/1048576:ℚ) (1594935558,1594935561) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (44937/1048576:ℚ) (67885636754,67885636760) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (1020023/1048576:ℚ) (9571860947646,9571860947652) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw87,pw251,![pw415,pw416,pw417,pw418]⟩

private def shift_10010101010110 : Fin 3 → ℚ := ![(97781/131072:ℚ), (-201969/262144:ℚ), (-16606061/16777216:ℚ)]

private def mixed_10010101010110 : ℚ := (14087/1024:ℚ)

private def form_10010101010110 : CornerBilinear := cornerBilinearOf 2 shift_10010101010110 mixed_10010101010110

private theorem check_10010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010110) (cross:=mixed_10010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010110) (ps:=profiles) box_10010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt92 pt89 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw88,pw102] (by decide +kernel) (gx:=gap41Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_10010101010111 : RayRectangle := box_1001010101011.half true true

private def box_100101010101110 : RayRectangle := box_10010101010111.half true false

private def pw419 := cornerPower qLo qHi (33277149/33554432:ℚ) (9869340741263,9869340741267) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (15139/33554432:ℚ) (49804194,49804197) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (801571/33554432:ℚ) (26884087662,26884087666) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (33015005/33554432:ℚ) (9746399368305,9746399368310) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw251,pw264,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (2084691/2097152:ℚ) (9905987425607,9905987425610) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (3923/2097152:ℚ) (474464703,474464707) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (77997/2097152:ℚ) (54226761807,54226761812) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (2035539/2097152:ℚ) (9538365779187,9538365779193) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw87,pw264,![pw423,pw424,pw425,pw426]⟩

private def shift_100101010101110 : Fin 3 → ℚ := ![(57315/65536:ℚ), (-74503/65536:ℚ), (-2087763/2097152:ℚ)]

private def mixed_100101010101110 : ℚ := (45023/2048:ℚ)

private def form_100101010101110 : CornerBilinear := cornerBilinearOf 2 shift_100101010101110 mixed_100101010101110

private theorem check_100101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101110) (cross:=mixed_100101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101110) (ps:=profiles) box_100101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt97 pt96 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw88,pw102] (by decide +kernel) (gx:=gap41Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_100101010101111 : RayRectangle := box_10010101010111.half true true

private def box_1001010101011110 : RayRectangle := box_100101010101111.half true false

private def pw427 := cornerPower qLo qHi (33378903/33554432:ℚ) (9917214837027,9917214837030) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (44457/33554432:ℚ) (274649920,274649923) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (699817/33554432:ℚ) (21679530017,21679530021) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (32985687/33554432:ℚ) (9732685077944,9732685077949) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw251,pw277,![pw427,pw428,pw429,pw430]⟩

private def pw431 := cornerPower qLo qHi (33456263/33554432:ℚ) (9953669015303,9953669015306) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (32903/33554432:ℚ) (170458043,170458046) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (1146745/33554432:ℚ) (47423802342,47423802347) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (32538759/33554432:ℚ) (9524506534439,9524506534445) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw87,pw277,![pw431,pw432,pw433,pw434]⟩

private def shift_1001010101011110 : Fin 3 → ℚ := ![(185331/262144:ℚ), (-36765/65536:ℚ), (-4156657/4194304:ℚ)]

private def mixed_1001010101011110 : ℚ := (547/1024:ℚ)

private def form_1001010101011110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101011110 mixed_1001010101011110

private theorem check_1001010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011110) (cross:=mixed_1001010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011110) (ps:=profiles) box_1001010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt99 pt98 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw88,pw102] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_1001010101011111 : RayRectangle := box_100101010101111.half true true

private def box_10010101010111110 : RayRectangle := box_1001010101011111.half false false

private def box_100101010101111100 : RayRectangle := box_10010101010111110.half true false

private def pw435 := cornerPower qLo qHi (16712981/16777216:ℚ) (9939384462604,9939384462607) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (31467/16777216:ℚ) (476455049,476455052) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (326379/16777216:ℚ) (19414795701,19414795705) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (16483605/16777216:ℚ) (9724045621406,9724045621411) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw251,pw302,![pw435,pw436,pw437,pw438]⟩

private def pw439 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (16711515/16777216:ℚ) (9938002655599,9938002655602) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (165/16777216:ℚ) (115801,115804) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (458917/16777216:ℚ) (33321626875,33321626879) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (16383835/16777216:ℚ) (9630925486757,9630925486762) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw439,pw277,![pw440,pw441,pw442,pw443]⟩

private def pw444 := cornerPower qLo qHi (33482785/33554432:ℚ) (9966178277660,9966178277663) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (6111/33554432:ℚ) (11825365,11825368) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (858079/33554432:ℚ) (29949312505,29949312509) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (32761889/33554432:ℚ) (9628232575688,9628232575694) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw439,pw302,![pw444,pw445,pw446,pw447]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw265.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw448 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw449 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap49Cap : ℚ := cornerBlendUpper qHi (-1/256:ℚ) (-1/512:ℚ) pw449.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((-1/512:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw449 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101111100 : Fin 3 → ℚ := ![(61553/131072:ℚ), (11101/32768:ℚ), (-16556767/16777216:ℚ)]

private def mixed_100101010101111100 : ℚ := (-1587/32:ℚ)

private def form_100101010101111100 : CornerBilinear := cornerBilinearOf 2 shift_100101010101111100 mixed_100101010101111100

private theorem check_100101010101111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101111100) (cross:=mixed_100101010101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101111100) (ps:=profiles) box_100101010101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt101 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_100101010101111101 : RayRectangle := box_10010101010111110.half true true

private theorem check_100101010101111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101010101111101) (main:=2) ![(1351/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(43/16384:ℚ), (27/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010111110 :=
  adaptiveCornerCheck_split box_10010101010111110 true check_100101010101111100 check_100101010101111101

private def box_10010101010111111 : RayRectangle := box_1001010101011111.half false true

private theorem check_10010101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010111111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010101010111111) (main:=2) ![(323/131072:ℚ), (0:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011111 :=
  adaptiveCornerCheck_split box_1001010101011111 false check_10010101010111110 check_10010101010111111

private theorem check_100101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101111 :=
  adaptiveCornerCheck_split box_100101010101111 true check_1001010101011110 check_1001010101011111

private theorem check_10010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010111 :=
  adaptiveCornerCheck_split box_10010101010111 true check_100101010101110 check_100101010101111

private theorem check_1001010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_split box_1001010101011 true check_10010101010110 check_10010101010111

private theorem check_100101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 false check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw450 := cornerPower qLo qHi (33199689/33554432:ℚ) (9832954043304,9832954043308) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (693833/33554432:ℚ) (21386449364,21386449368) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (2451895/33554432:ℚ) (158157390614,158157390622) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (32151113/33554432:ℚ) (9345290290755,9345290290762) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw66,pw87,![pw450,pw451,pw452,pw453]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(204025/524288:ℚ), (-215975/524288:ℚ), (-4097643/4194304:ℚ)]

private def mixed_100101010110 : ℚ := (65819/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt89 pt86 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw88,pw69,pw102] (by decide +kernel) (gx:=gap34Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def box_1001010101110 : RayRectangle := box_100101010111.half true false

private def box_10010101011100 : RayRectangle := box_1001010101110.half false false

private def pw454 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (16500373/16777216:ℚ) (9739728443751,9739728443756) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (247445/16777216:ℚ) (12518472716,12518472720) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (1063275/16777216:ℚ) (126210989669,126210989676) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (16238229/16777216:ℚ) (9495618887462,9495618887468) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw454,pw87,![pw455,pw456,pw457,pw458]⟩

private def pw459 := cornerPower qLo qHi (33331331/33554432:ℚ) (9894822111564,9894822111567) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (301187/33554432:ℚ) (5697949455,5697949458) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (1795965/33554432:ℚ) (96559769957,96559769963) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (32282755/33554432:ℚ) (9406010007308,9406010007315) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw454,pw251,![pw459,pw460,pw461,pw462]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw98.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011100 : Fin 3 → ℚ := ![(116669/262144:ℚ), (-130937/262144:ℚ), (-16448275/16777216:ℚ)]

private def mixed_10010101011100 : ℚ := (651/128:ℚ)

private def form_10010101011100 : CornerBilinear := cornerBilinearOf 2 shift_10010101011100 mixed_10010101011100

private theorem check_10010101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011100) (cross:=mixed_10010101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011100) (ps:=profiles) box_10010101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt96 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw69,pw102] (by decide +kernel) (gx:=gap50Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_10010101011101 : RayRectangle := box_1001010101110.half false true

private theorem check_10010101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010101011101) (main:=2) ![(1959/262144:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_split box_1001010101110 false check_10010101011100 check_10010101011101

private def box_1001010101111 : RayRectangle := box_100101010111.half true true

private theorem check_1001010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001010101111) (main:=2) ![(1/256:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_split box_100101010111 true check_1001010101110 check_1001010101111

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 true check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def box_10010101100 : RayRectangle := box_1001010110.half false false

private def pw463 := cornerPower qLo qHi (31901921/33554432:ℚ) (9230748707331,9230748707339) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (2541793/33554432:ℚ) (167446327983,167446327990) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (4798239/33554432:ℚ) (458387609926,458387609939) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (32950497/33554432:ℚ) (9716233413490,9716233413495) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw308,pw42,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower qLo qHi (16516143/16777216:ℚ) (9754486363312,9754486363317) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (787503/16777216:ℚ) (78420308296,78420308301) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (1833937/16777216:ℚ) (299446546146,299446546156) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (15991855/16777216:ℚ) (9268285693674,9268285693682) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw308,pw66,![pw467,pw468,pw469,pw470]⟩

private def shift_10010101100 : Fin 3 → ℚ := ![(161593/262144:ℚ), (-802149/1048576:ℚ), (-16782129/16777216:ℚ)]

private def mixed_10010101100 : ℚ := (30015/4096:ℚ)

private def form_10010101100 : CornerBilinear := cornerBilinearOf 2 shift_10010101100 mixed_10010101100

private theorem check_10010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101100) (cross:=mixed_10010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101100) (ps:=profiles) box_10010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt86 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw69,pw228,pw102] (by decide +kernel) (gx:=gap43Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10010101101 : RayRectangle := box_1001010110.half false true

private def box_100101011010 : RayRectangle := box_10010101101.half true false

private def pw471 := cornerPower qLo qHi (8115271/8388608:ℚ) (9488495273982,9488495273988) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (513095/8388608:ℚ) (119305509161,119305509168) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (1059769/8388608:ℚ) (376656069956,376656069968) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw308,pw308,![pw471,pw472,pw473,pw471]⟩

private def pw474 := cornerPower qLo qHi (32924411/33554432:ℚ) (9704044587753,9704044587758) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (2515707/33554432:ℚ) (164730798698,164730798706) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (4824325/33554432:ℚ) (462343707365,462343707378) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (31875835/33554432:ℚ) (9218788390502,9218788390510) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw42,pw308,![pw474,pw475,pw476,pw477]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw69.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw69 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011010 : Fin 3 → ℚ := ![(41909/262144:ℚ), (-14433/131072:ℚ), (-16039947/16777216:ℚ)]

private def mixed_100101011010 : ℚ := (7619/16384:ℚ)

private def form_100101011010 : CornerBilinear := cornerBilinearOf 2 shift_100101011010 mixed_100101011010

private theorem check_100101011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011010) (cross:=mixed_100101011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011010) (ps:=profiles) box_100101011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt109 pt84 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw69,pw46,pw102] (by decide +kernel) (gx:=gap51Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_100101011011 : RayRectangle := box_10010101101.half true true

private def pw478 := cornerPower qLo qHi (4185689/4194304:ℚ) (9967464812501,9967464812504) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (253529/4194304:ℚ) (117088317070,117088317077) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (532903/4194304:ℚ) (380062475460,380062475471) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (3923545/4194304:ℚ) (8996338317188,8996338317197) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw42,pw66,![pw478,pw479,pw480,pw481]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw88.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011011 : Fin 3 → ℚ := ![(713/4096:ℚ), (-77217/524288:ℚ), (-8049201/8388608:ℚ)]

private def mixed_100101011011 : ℚ := (10101/16384:ℚ)

private def form_100101011011 : CornerBilinear := cornerBilinearOf 2 shift_100101011011 mixed_100101011011

private theorem check_100101011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011011) (cross:=mixed_100101011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011011) (ps:=profiles) box_100101011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt108 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw69,pw228,pw89] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private theorem check_10010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101101 :=
  adaptiveCornerCheck_split box_10010101101 true check_100101011010 check_100101011011

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_split box_1001010110 false check_10010101100 check_10010101101

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def box_100101011100 : RayRectangle := box_10010101110.half false false

private def box_1001010111000 : RayRectangle := box_100101011100.half true false

private def pw482 := cornerPower qLo qHi (32891713/33554432:ℚ) (9688774245718,9688774245723) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (910145/33554432:ℚ) (32880275739,32880275744) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (2759871/33554432:ℚ) (190781309078,190781309086) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (32367425/33554432:ℚ) (9445140588677,9445140588684) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw66,pw454,![pw482,pw483,pw484,pw485]⟩

private def pw486 := cornerPower qLo qHi (16661817/16777216:ℚ) (9891200795109,9891200795113) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (671033/16777216:ℚ) (60849979362,60849979367) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (1688263/16777216:ℚ) (262632776387,262632776397) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (15875385/16777216:ℚ) (9161526178259,9161526178267) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw308,pw454,![pw486,pw487,pw488,pw489]⟩

private def pw490 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap53Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-3/64:ℚ) pw490.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw490 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111000 : Fin 3 → ℚ := ![(60135/262144:ℚ), (-57107/262144:ℚ), (-2026051/2097152:ℚ)]

private def mixed_1001010111000 : ℚ := (9301/8192:ℚ)

private def form_1001010111000 : CornerBilinear := cornerBilinearOf 2 shift_1001010111000 mixed_1001010111000

private theorem check_1001010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111000) (cross:=mixed_1001010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111000) (ps:=profiles) box_1001010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt112 pt108 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw88,pw67,pw102] (by decide +kernel) (gx:=gap43Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_1001010111001 : RayRectangle := box_100101011100.half true true

private theorem check_1001010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111001 :=
  adaptiveCornerCheck_omitted (r:=box_1001010111001) (main:=2) ![⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(58612799235,58612799240),
    (1669361864012,1669361864069),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9629511313651,9629511313660),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011100 :=
  adaptiveCornerCheck_split box_100101011100 true check_1001010111000 check_1001010111001

private def box_100101011101 : RayRectangle := box_10010101110.half false true

private theorem check_100101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101011101) (main:=2) ![(11877/524288:ℚ), (1/256:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_split box_10010101110 false check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010101111) (main:=2) ![(97/8192:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_100101100 : RayRectangle := box_10010110.half false false

private def pw491 := cornerPower qLo qHi (31216601/33554432:ℚ) (8918437953312,8918437953322) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (6050777/33554432:ℚ) (662041154903,662041154918) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (8629287/33554432:ℚ) (1162060597494,1162060597514) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (33313753/33554432:ℚ) (9886552658477,9886552658481) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw208,pw15,![pw491,pw492,pw493,pw494]⟩

private def pw495 := cornerPower qLo qHi (33327933/33554432:ℚ) (9893223346128,9893223346131) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (3967805/33554432:ℚ) (339174699500,339174699511) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (6517955/33554432:ℚ) (744868502012,744868502028) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (31230781/33554432:ℚ) (8924859743264,8924859743274) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw208,pw42,![pw495,pw496,pw497,pw498]⟩

private def shift_100101100 : Fin 3 → ℚ := ![(419833/1048576:ℚ), (-993149/2097152:ℚ), (-4193955/4194304:ℚ)]

private def mixed_100101100 : ℚ := (326323/131072:ℚ)

private def form_100101100 : CornerBilinear := cornerBilinearOf 2 shift_100101100 mixed_100101100

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101100) (cross:=mixed_100101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101100) (ps:=profiles) box_100101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt84 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw46,pw172,pw183] (by decide +kernel) (gx:=gap28Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100101101 : RayRectangle := box_10010110.half false true

private def box_1001011010 : RayRectangle := box_100101101.half true false

private def pw499 := cornerPower qLo qHi (16131735/16777216:ℚ) (9397105752337,9397105752344) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (2500247/16777216:ℚ) (489387516524,489387516537) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (3791209/16777216:ℚ) (946685846207,946685846225) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw208,pw208,![pw499,pw500,pw501,pw499]⟩

private def pw502 := cornerPower qLo qHi (16621709/16777216:ℚ) (9853489566740,9853489566744) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (2990221/16777216:ℚ) (649885373432,649885373447) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (4349811/16777216:ℚ) (1177108545516,1177108545536) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (15573133/16777216:ℚ) (8886610104797,8886610104807) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw15,pw208,![pw502,pw503,pw504,pw505]⟩

private def shift_1001011010 : Fin 3 → ℚ := ![(96195/1048576:ℚ), (-6465/262144:ℚ), (-7884859/8388608:ℚ)]

private def mixed_1001011010 : ℚ := (9189/65536:ℚ)

private def form_1001011010 : CornerBilinear := cornerBilinearOf 2 shift_1001011010 mixed_1001011010

private theorem check_1001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011010) (cross:=mixed_1001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011010) (ps:=profiles) box_1001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt116 pt83 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw55,pw56,pw102] (by decide +kernel) (gx:=gap29Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1001011011 : RayRectangle := box_100101101.half true true

private def box_10010110110 : RayRectangle := box_1001011011.half true false

private def box_100101101100 : RayRectangle := box_10010110110.half false false

private def pw506 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (16396613/16777216:ℚ) (9642833337371,9642833337376) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (2240837/16777216:ℚ) (411388383110,411388383122) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (3526331/16777216:ℚ) (844017479253,844017479270) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (15872325/16777216:ℚ) (9158727457987,9158727457996) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw208,pw506,![pw507,pw508,pw509,pw510]⟩

private def pw511 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (16376283/16777216:ℚ) (9623890312290,9623890312295) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (2744795/16777216:ℚ) (567396510854,567396510868) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (4070949/16777216:ℚ) (1059765193554,1059765193573) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (15851995/16777216:ℚ) (9140141360870,9140141360878) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw511,pw208,![pw512,pw513,pw514,pw515]⟩

private def pw516 := cornerPower qLo qHi (33279297/33554432:ℚ) (9870350467171,9870350467175) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (4967745/33554432:ℚ) (484317334355,484317334368) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (7615167/33554432:ℚ) (953174627625,953174627643) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (31182145/33554432:ℚ) (8902840748191,8902840748201) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw511,pw506,![pw516,pw517,pw518,pw519]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw46.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap55Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw228.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw228 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101101100 : Fin 3 → ℚ := ![(26671/262144:ℚ), (-11809/262144:ℚ), (-7919557/8388608:ℚ)]

private def mixed_100101101100 : ℚ := (3025/16384:ℚ)

private def form_100101101100 : CornerBilinear := cornerBilinearOf 2 shift_100101101100 mixed_100101101100

private theorem check_100101101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101100) (cross:=mixed_100101101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101100) (ps:=profiles) box_100101101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt118 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw46,pw43,pw89] (by decide +kernel) (gx:=gap54Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_100101101101 : RayRectangle := box_10010110110.half false true

private theorem check_100101101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101101101) (main:=2) ![(46077/524288:ℚ), (53791/1048576:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (74049/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110110 :=
  adaptiveCornerCheck_split box_10010110110 false check_100101101100 check_100101101101

private def box_10010110111 : RayRectangle := box_1001011011.half true true

private theorem check_10010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010110111) (main:=2) ![(72011/1048576:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (27741/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011011 :=
  adaptiveCornerCheck_split box_1001011011 true check_10010110110 check_10010110111

private theorem check_100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101 :=
  adaptiveCornerCheck_split box_100101101 true check_1001011010 check_1001011011

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_split box_10010110 false check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def box_10010111000 : RayRectangle := box_1001011100.half true false

private def box_100101110000 : RayRectangle := box_10010111000.half false false

private def pw520 := cornerPower qLo qHi (16424257/16777216:ℚ) (9668613428183,9668613428188) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (1744193/16777216:ℚ) (276556057914,276556057924) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (2974399/16777216:ℚ) (644443596657,644443596672) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (15899969/16777216:ℚ) (9184022510406,9184022510415) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw506,pw42,![pw520,pw521,pw522,pw523]⟩

private def pw524 := cornerPower qLo qHi (16696975/16777216:ℚ) (9924301533438,9924301533442) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (1492623/16777216:ℚ) (216057488373,216057488381) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (2701681/16777216:ℚ) (553335716434,553335716448) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (15648399/16777216:ℚ) (8954779749289,8954779749299) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw506,pw308,![pw524,pw525,pw526,pw527]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw67.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110000 : Fin 3 → ℚ := ![(73073/524288:ℚ), (-6461/65536:ℚ), (-15996967/16777216:ℚ)]

private def mixed_100101110000 : ℚ := (1527/4096:ℚ)

private def form_100101110000 : CornerBilinear := cornerBilinearOf 2 shift_100101110000 mixed_100101110000

private theorem check_100101110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110000) (cross:=mixed_100101110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110000) (ps:=profiles) box_100101110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt110 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw67,pw46,pw89] (by decide +kernel) (gx:=gap56Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_100101110001 : RayRectangle := box_10010111000.half false true

private theorem check_100101110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101110001) (main:=2) ![(53791/1048576:ℚ), (11877/524288:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111000 :=
  adaptiveCornerCheck_split box_10010111000 false check_100101110000 check_100101110001

private def box_10010111001 : RayRectangle := box_1001011100.half true true

private theorem check_10010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010111001) (main:=2) ![(4705/131072:ℚ), (97/8192:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (24711/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_split box_1001011100 true check_10010111000 check_10010111001

private def box_1001011101 : RayRectangle := box_100101110.half false true

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001011101) (main:=2) ![(72011/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101111) (main:=2) ![(4705/131072:ℚ), (0:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_10011000 : RayRectangle := box_1001100.half true false

private def pw528 := cornerPower qLo qHi (29797739/33554432:ℚ) (8284549644602,8284549644616) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (8826219/33554432:ℚ) (1204373160325,1204373160345) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (12145301/33554432:ℚ) (1997515231413,1997515231437) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (33992043/33554432:ℚ) (10207495090781,10207495090785) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw15,pw173,![pw528,pw529,pw530,pw531]⟩

private def pw532 := cornerPower qLo qHi (30043053/33554432:ℚ) (8392909947676,8392909947689) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (13265837/33554432:ℚ) (2297396555093,2297396555119) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (16094291/33554432:ℚ) (3120852681708,3120852681735) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (34237357/33554432:ℚ) (10324498377340,10324498377345) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw173,pw7,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (32174635/33554432:ℚ) (9356129133947,9356129133954) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (11203115/33554432:ℚ) (1757544279481,1757544279504) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (13962709/33554432:ℚ) (2491596169365,2491596169391) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw173,pw173,![pw536,pw537,pw538,pw536]⟩

private def shift_10011000 : Fin 3 → ℚ := ![(-133713/524288:ℚ), (110339/1048576:ℚ), (-13896153/16777216:ℚ)]

private def mixed_10011000 : ℚ := (-21259/65536:ℚ)

private def form_10011000 : CornerBilinear := cornerBilinearOf 2 shift_10011000 mixed_10011000

private theorem check_10011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011000) (cross:=mixed_10011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011000) (ps:=profiles) box_10011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt123 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw19,pw16,pw99] (by decide +kernel) (gx:=gap21Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_10011001 : RayRectangle := box_1001100.half true true

private def box_100110010 : RayRectangle := box_10011001.half false false

private def pw539 := cornerPower qLo qHi (31168785/33554432:ℚ) (8896795785314,8896795785324) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (10197265/33554432:ℚ) (1514092793297,1514092793320) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (12871407/33554432:ℚ) (2190076437841,2190076437866) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (33265937/33554432:ℚ) (9864070854166,9864070854169) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw192,pw173,![pw539,pw540,pw541,pw542]⟩

private def pw543 := cornerPower qLo qHi (16599611/16777216:ℚ) (9832734821332,9832734821336) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (4016699/16777216:ℚ) (1037468855332,1037468855351) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (5420485/16777216:ℚ) (1668352544546,1668352544569) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (15551035/16777216:ℚ) (8866632115410,8866632115421) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw192,pw15,![pw543,pw544,pw545,pw546]⟩

private def shift_100110010 : Fin 3 → ℚ := ![(101277/131072:ℚ), (-1821095/2097152:ℚ), (-2411385/2097152:ℚ)]

private def mixed_100110010 : ℚ := (188781/65536:ℚ)

private def form_100110010 : CornerBilinear := cornerBilinearOf 2 shift_100110010 mixed_100110010

private theorem check_100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110010) (cross:=mixed_100110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110010) (ps:=profiles) box_100110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt83 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw56,pw19,pw183] (by decide +kernel) (gx:=gap45Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_100110011 : RayRectangle := box_10011001.half false true

private def box_1001100110 : RayRectangle := box_100110011.half true false

private def pw547 := cornerPower qLo qHi (32179425/33554432:ℚ) (9358336914956,9358336914963) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (9110753/33554432:ℚ) (1266488282292,1266488282312) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (11860767/33554432:ℚ) (1923853976743,1923853976767) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw192,pw192,![pw547,pw548,pw549,pw547]⟩

private def pw550 := cornerPower qLo qHi (33181269/33554432:ℚ) (9824308582926,9824308582931) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (10112597/33554432:ℚ) (1494215835969,1494215835991) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (12956075/33554432:ℚ) (2212953778467,2212953778492) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (31084117/33554432:ℚ) (8858521532202,8858521532213) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw173,pw192,![pw550,pw551,pw552,pw553]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw56.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001100110 : Fin 3 → ℚ := ![(33381/524288:ℚ), (8953/524288:ℚ), (-15546339/16777216:ℚ)]

private def mixed_1001100110 : ℚ := (2003/32768:ℚ)

private def form_1001100110 : CornerBilinear := cornerBilinearOf 2 shift_1001100110 mixed_1001100110

private theorem check_1001100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100110) (cross:=mixed_1001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100110) (ps:=profiles) box_1001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt128 pt125 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw45,pw342,pw102] (by decide +kernel) (gx:=gap57Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1001100111 : RayRectangle := box_100110011.half true true

private def box_10011001110 : RayRectangle := box_1001100111.half false false

private def box_100110011100 : RayRectangle := box_10011001110.half true false

private def pw554 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (32688105/33554432:ℚ) (9593886860100,9593886860105) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (8570857/33554432:ℚ) (1149614104780,1149614104800) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (11352087/33554432:ℚ) (1794729797555,1794729797578) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (31639529/33554432:ℚ) (9110704153599,9110704153608) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw192,pw554,![pw555,pw556,pw557,pw558]⟩

private def pw559 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (32680063/33554432:ℚ) (9590146127574,9590146127580) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (9611391/33554432:ℚ) (1378551455244,1378551455265) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (12408705/33554432:ℚ) (2066612544993,2066612545018) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (31631487/33554432:ℚ) (9107034097470,9107034097479) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw559,pw192,![pw560,pw561,pw562,pw563]⟩

private def pw564 := cornerPower qLo qHi (16593765/16777216:ℚ) (9827246879752,9827246879757) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (4535141/16777216:ℚ) (1257583057942,1257583057962) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (5950619/16777216:ℚ) (1934268880529,1934268880553) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (15545189/16777216:ℚ) (8861349737876,8861349737886) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw559,pw554,![pw564,pw565,pw566,pw567]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw56.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap59Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw172.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw172 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110011100 : Fin 3 → ℚ := ![(8945/131072:ℚ), (1739/262144:ℚ), (-15603929/16777216:ℚ)]

private def mixed_100110011100 : ℚ := (1213/16384:ℚ)

private def form_100110011100 : CornerBilinear := cornerBilinearOf 2 shift_100110011100 mixed_100110011100

private theorem check_100110011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110011100) (cross:=mixed_100110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110011100) (ps:=profiles) box_100110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt130 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw56,pw182,pw89] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_100110011101 : RayRectangle := box_10011001110.half true true

private theorem check_100110011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110011101) (main:=2) ![(20383/131072:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(193339/1048576:ℚ), (17589/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001110 :=
  adaptiveCornerCheck_split box_10011001110 true check_100110011100 check_100110011101

private def box_10011001111 : RayRectangle := box_1001100111.half false true

private theorem check_10011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011001111) (main:=2) ![(189927/1048576:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (166257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100111 :=
  adaptiveCornerCheck_split box_1001100111 false check_10011001110 check_10011001111

private theorem check_100110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011 :=
  adaptiveCornerCheck_split box_100110011 true check_1001100110 check_1001100111

private theorem check_10011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001 :=
  adaptiveCornerCheck_split box_10011001 false check_100110010 check_100110011

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_split box_1001100 true check_10011000 check_10011001

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def box_100110100 : RayRectangle := box_10011010.half false false

private def pw568 := cornerPower qLo qHi (31195621/33554432:ℚ) (8908939732287,8908939732297) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (14418405/33554432:ℚ) (2621705903178,2621705903204) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (17038875/33554432:ℚ) (3416105789774,3416105789802) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (33292773/33554432:ℚ) (9876686097864,9876686097867) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw333,pw7,![pw568,pw569,pw570,pw571]⟩

private def pw572 := cornerPower qLo qHi (33182021/33554432:ℚ) (9824661480534,9824661480539) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (12210501/33554432:ℚ) (2014537963591,2014537963616) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (15052475/33554432:ℚ) (2806777726612,2806777726639) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (31084869/33554432:ℚ) (8858861206445,8858861206455) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw333,pw173,![pw572,pw573,pw574,pw575]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw182.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110100 : Fin 3 → ℚ := ![(7449/16384:ℚ), (-452761/1048576:ℚ), (-18361125/16777216:ℚ)]

private def mixed_100110100 : ℚ := (72591/65536:ℚ)

private def form_100110100 : CornerBilinear := cornerBilinearOf 2 shift_100110100 mixed_100110100

private theorem check_100110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110100) (cross:=mixed_100110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110100) (ps:=profiles) box_100110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt125 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw342,pw32,pw183] (by decide +kernel) (gx:=gap60Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100110101 : RayRectangle := box_10011010.half false true

private def box_1001101010 : RayRectangle := box_100110101.half true false

private def pw576 := cornerPower qLo qHi (16092841/16777216:ℚ) (9361221147284,9361221147291) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (6655657/16777216:ℚ) (2309891867965,2309891867991) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (8024407/16777216:ℚ) (3106887293734,3106887293761) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw333,pw333,![pw576,pw577,pw578,pw576]⟩

private def pw579 := cornerPower qLo qHi (4149613/4194304:ℚ) (9831646718415,9831646718419) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (1790317/4194304:ℚ) (2594130761466,2594130761493) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (2141843/4194304:ℚ) (3446619929800,3446619929828) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (3887469/4194304:ℚ) (8865584764171,8865584764181) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw7,pw333,![pw579,pw580,pw581,pw582]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw342.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw342 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101010 : Fin 3 → ℚ := ![(6519/131072:ℚ), (43717/1048576:ℚ), (-15363925/16777216:ℚ)]

private def mixed_1001101010 : ℚ := (1057/32768:ℚ)

private def form_1001101010 : CornerBilinear := cornerBilinearOf 2 shift_1001101010 mixed_1001101010

private theorem check_1001101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101010) (cross:=mixed_1001101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101010) (ps:=profiles) box_1001101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt135 pt80 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw191,pw159,pw102] (by decide +kernel) (gx:=gap61Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1001101011 : RayRectangle := box_100110101.half true true

private def box_10011010110 : RayRectangle := box_1001101011.half false false

private def box_100110101100 : RayRectangle := box_10011010110.half true false

private def pw583 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (8170759/8388608:ℚ) (9591528954399,9591528954405) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (3190023/8388608:ℚ) (2160132790911,2160132790936) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (3887865/8388608:ℚ) (2955672061919,2955672061946) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (7908615/8388608:ℚ) (9108390795496,9108390795505) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw333,pw583,![pw584,pw585,pw586,pw587]⟩

private def pw588 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (16345591/16777216:ℚ) (9595318267613,9595318267619) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (6908407/16777216:ℚ) (2450458834440,2450458834466) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (8295945/16777216:ℚ) (3275162320031,3275162320058) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (15821303/16777216:ℚ) (9112108521115,9112108521123) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw588,pw333,![pw589,pw590,pw591,pw592]⟩

private def pw593 := cornerPower qLo qHi (33187911/33554432:ℚ) (9827425694099,9827425694103) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (13264967/33554432:ℚ) (2297157756798,2297157756824) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (16095161/33554432:ℚ) (3121120072550,3121120072577) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (31090759/33554432:ℚ) (8861521853145,8861521853155) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw588,pw583,![pw593,pw594,pw595,pw596]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw342.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw342 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap63Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw19.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110101100 : Fin 3 → ℚ := ![(13769/262144:ℚ), (2273/65536:ℚ), (-7708461/8388608:ℚ)]

private def mixed_100110101100 : ℚ := (625/16384:ℚ)

private def form_100110101100 : CornerBilinear := cornerBilinearOf 2 shift_100110101100 mixed_100110101100

private theorem check_100110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110101100) (cross:=mixed_100110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110101100) (ps:=profiles) box_100110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt137 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw342,pw16,pw89] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_100110101101 : RayRectangle := box_10011010110.half true true

private theorem check_100110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110101101) (main:=2) ![(4365/16384:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(157965/524288:ℚ), (125939/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010110 :=
  adaptiveCornerCheck_split box_10011010110 true check_100110101100 check_100110101101

private def box_10011010111 : RayRectangle := box_1001101011.half false true

private theorem check_10011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011010111) (main:=2) ![(311965/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (283237/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101011 :=
  adaptiveCornerCheck_split box_1001101011 false check_10011010110 check_10011010111

private theorem check_100110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101 :=
  adaptiveCornerCheck_split box_100110101 true check_1001101010 check_1001101011

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_split box_10011010 false check_100110100 check_100110101

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half true false

private def box_1001101100 : RayRectangle := box_100110110.half false false

private def box_10011011000 : RayRectangle := box_1001101100.half false false

private def box_100110110000 : RayRectangle := box_10011011000.half true false

private def pw597 := cornerPower qLo qHi (16338489/16777216:ℚ) (9588711284161,9588711284167) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (5328441/16777216:ℚ) (1623674237240,1623674237263) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (6730183/16777216:ℚ) (2351020601432,2351020601458) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (15814201/16777216:ℚ) (9105626368251,9105626368260) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw173,pw559,![pw597,pw598,pw599,pw600]⟩

private def pw601 := cornerPower qLo qHi (32678153/33554432:ℚ) (9589257771094,9589257771100) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (11706633/33554432:ℚ) (1884379177112,1884379177137) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (14507767/33554432:ℚ) (2647506187854,2647506187881) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (31629577/33554432:ℚ) (9106162527933,9106162527942) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw583,pw173,![pw601,pw602,pw603,pw604]⟩

private def pw605 := cornerPower qLo qHi (4147455/4194304:ℚ) (9823544143913,9823544143917) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (1394943/4194304:ℚ) (1746722730319,1746722730343) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (1750785/4194304:ℚ) (2503930639953,2503930639980) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (3885311/4194304:ℚ) (8857785738394,8857785738404) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw583,pw559,![pw605,pw606,pw607,pw608]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw182.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap65Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw45.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110110000 : Fin 3 → ℚ := ![(15521/262144:ℚ), (11673/524288:ℚ), (-15506583/16777216:ℚ)]

private def mixed_100110110000 : ℚ := (107/2048:ℚ)

private def form_100110110000 : CornerBilinear := cornerBilinearOf 2 shift_100110110000 mixed_100110110000

private theorem check_100110110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110110000) (cross:=mixed_100110110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110110000) (ps:=profiles) box_100110110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt140 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw182,pw342,pw89] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_100110110001 : RayRectangle := box_10011011000.half true true

private theorem check_100110110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110110001) (main:=2) ![(109149/524288:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(125939/524288:ℚ), (193339/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011000 :=
  adaptiveCornerCheck_split box_10011011000 true check_100110110000 check_100110110001

private def box_10011011001 : RayRectangle := box_1001101100.half false true

private theorem check_10011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011011001) (main:=2) ![(62031/262144:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(283237/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_split box_1001101100 false check_10011011000 check_10011011001

private def box_1001101101 : RayRectangle := box_100110110.half false true

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001101101) (main:=2) ![(4365/16384:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 false check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half true true

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110111) (main:=2) ![(109149/524288:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (166257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 true check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def box_1001110000 : RayRectangle := box_100111000.half false false

private def box_10011100000 : RayRectangle := box_1001110000.half true false

private def box_100111000000 : RayRectangle := box_10011100000.half false false

private def pw609 := cornerPower qLo qHi (16361471/16777216:ℚ) (9610097491120,9610097491125) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (3254271/16777216:ℚ) (743164257969,743164257985) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (4610049/16777216:ℚ) (1290664265256,1290664265277) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (15837183/16777216:ℚ) (9126608707439,9126608707447) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw15,pw511,![pw609,pw610,pw611,pw612]⟩

private def pw613 := cornerPower qLo qHi (32702001/33554432:ℚ) (9600351846822,9600351846827) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (7536177/33554432:ℚ) (937551691154,937551691172) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (10289615/33554432:ℚ) (1535883538819,1535883538841) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (31653425/33554432:ℚ) (9117047033856,9117047033864) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw554,pw15,![pw613,pw614,pw615,pw616]⟩

private def pw617 := cornerPower qLo qHi (33217383/33554432:ℚ) (9841261396893,9841261396897) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (7002983/33554432:ℚ) (834613889868,834613889885) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (9774233/33554432:ℚ) (1415753255029,1415753255051) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (31120231/33554432:ℚ) (8874839453113,8874839453124) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw554,pw511,![pw617,pw618,pw619,pw620]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw43.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap67Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw55.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111000000 : Fin 3 → ℚ := ![(42601/524288:ℚ), (-1873/131072:ℚ), (-7856329/8388608:ℚ)]

private def mixed_100111000000 : ℚ := (911/8192:ℚ)

private def form_100111000000 : CornerBilinear := cornerBilinearOf 2 shift_100111000000 mixed_100111000000

private theorem check_100111000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111000000) (cross:=mixed_100111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111000000) (ps:=profiles) box_100111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt143 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw43,pw56,pw89] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_100111000001 : RayRectangle := box_10011100000.half false true

private theorem check_100111000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111000001) (main:=2) ![(137767/1048576:ℚ), (46077/524288:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100000 :=
  adaptiveCornerCheck_split box_10011100000 false check_100111000000 check_100111000001

private def box_10011100001 : RayRectangle := box_1001110000.half true true

private theorem check_10011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011100001) (main:=2) ![(14263/131072:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (94519/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_split box_1001110000 true check_10011100000 check_10011100001

private def box_1001110001 : RayRectangle := box_100111000.half false true

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001110001) (main:=2) ![(20383/131072:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111001) (main:=2) ![(14263/131072:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (74049/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 true check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half false true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011101) (main:=2) ![(109149/524288:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 false check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half true true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001111) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw621 := cornerPower qLo qHi (27807163/33554432:ℚ) (7424681418225,7424681418243) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (19418555/33554432:ℚ) (4202610397237,4202610397264) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (22524485/33554432:ℚ) (5316806829432,5316806829458) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (36195771/33554432:ℚ) (11276072287670,11276072287682) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw7,pw121,![pw621,pw622,pw623,pw624]⟩

private def pw625 := cornerPower qLo qHi (28104811/33554432:ℚ) (7551038222136,7551038222154) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (30615445/33554432:ℚ) (8647761990240,8647761990252) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (36493419/33554432:ℚ) (11423393094704,11423393094717) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw121,pw0,![pw625,pw625,pw626,pw627]⟩

private def pw628 := cornerPower qLo qHi (32384359/33554432:ℚ) (9452973897873,9452973897879) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (23995751/33554432:ℚ) (5877664893690,5877664893714) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (26335897/33554432:ℚ) (6811756723563,6811756723583) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw121,pw121,![pw628,pw629,pw630,pw628]⟩

private def shift_101000 : Fin 3 → ℚ := ![(-1519163/4194304:ℚ), (1051027/4194304:ℚ), (-5652693/8388608:ℚ)]

private def mixed_101000 : ℚ := (-378757/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt146 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw44,pw147,pw366] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def box_10100100 : RayRectangle := box_1010010.half true false

private def pw631 := cornerPower qLo qHi (30249165/33554432:ℚ) (8484355064683,8484355064696) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (17666253/33554432:ℚ) (3617602255519,3617602255547) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (20082483/33554432:ℚ) (4432618689906,4432618689933) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (34443469/33554432:ℚ) (10423184112589,10423184112595) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw7,pw138,![pw631,pw632,pw633,pw634]⟩

private def pw635 := cornerPower qLo qHi (15173241/16777216:ℚ) (8527658408222,8527658408234) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (10978937/16777216:ℚ) (5106389462179,5106389462205) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (12089735/16777216:ℚ) (5949149734609,5949149734632) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (17270393/16777216:ℚ) (10469899486775,10469899486782) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw138,pw121,![pw635,pw636,pw637,pw638]⟩

private def pw639 := cornerPower qLo qHi (16141537/16777216:ℚ) (9406157321903,9406157321909) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (9850081/16777216:ℚ) (4299616528199,4299616528227) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (11121439/16777216:ℚ) (5211836950860,5211836950886) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw138,pw138,![pw639,pw640,pw641,pw639]⟩

private def pw642 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_10100100 : Fin 3 → ℚ := ![(2590293/2097152:ℚ), (-1183245/1048576:ℚ), (-27654523/16777216:ℚ)]

private def mixed_10100100 : ℚ := (252705/131072:ℚ)

private def form_10100100 : CornerBilinear := cornerBilinearOf 2 shift_10100100 mixed_10100100

private theorem check_10100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100100) (cross:=mixed_10100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100100) (ps:=profiles) box_10100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt149 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw642,pw112,pw99] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10100101 : RayRectangle := box_1010010.half true true

private def box_101001010 : RayRectangle := box_10100101.half false false

private def pw643 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (31265985/33554432:ℚ) (8940810184294,8940810184304) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (18683073/33554432:ℚ) (3953133949789,3953133949817) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (21162815/33554432:ℚ) (4816458509608,4816458509634) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (33363137/33554432:ℚ) (9909791517230,9909791517233) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw643,pw138,![pw644,pw645,pw646,pw647]⟩

private def pw648 := cornerPower qLo qHi (16611451/16777216:ℚ) (9843853103540,9843853103544) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (8222843/16777216:ℚ) (3229538347185,3229538347213) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (9602949/16777216:ℚ) (4129898498956,4129898498983) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (15562875/16777216:ℚ) (8877334160452,8877334160462) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw643,pw7,![pw648,pw649,pw650,pw651]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001010 : Fin 3 → ℚ := ![(46131/1048576:ℚ), (14295/262144:ℚ), (-15251349/16777216:ℚ)]

private def mixed_101001010 : ℚ := (2875/131072:ℚ)

private def form_101001010 : CornerBilinear := cornerBilinearOf 2 shift_101001010 mixed_101001010

private theorem check_101001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001010) (cross:=mixed_101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001010) (ps:=profiles) box_101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt80 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw159,pw642,pw183] (by decide +kernel) (gx:=gap68Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_101001011 : RayRectangle := box_10100101.half false true

private def box_1010010110 : RayRectangle := box_101001011.half true false

private def pw652 := cornerPower qLo qHi (16121003/16777216:ℚ) (9387199071541,9387199071548) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (8780971/16777216:ℚ) (3583805563397,3583805563424) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (10093397/16777216:ℚ) (4469165616952,4469165616979) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw643,pw643,![pw652,pw653,pw654,pw652]⟩

private def pw655 := cornerPower qLo qHi (4157239/4194304:ℚ) (9860299565202,9860299565206) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (2322231/4194304:ℚ) (3917903791890,3917903791918) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (2658505/4194304:ℚ) (4854470709234,4854470709261) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (3895095/4194304:ℚ) (8893165463925,8893165463935) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw138,pw643,![pw655,pw656,pw657,pw658]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw159.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap70Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw159.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010110 : Fin 3 → ℚ := ![(43317/1048576:ℚ), (15477/262144:ℚ), (-950103/1048576:ℚ)]

private def mixed_1010010110 : ℚ := (1183/65536:ℚ)

private def form_1010010110 : CornerBilinear := cornerBilinearOf 2 shift_1010010110 mixed_1010010110

private theorem check_1010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010110) (cross:=mixed_1010010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010110) (ps:=profiles) box_1010010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt154 pt151 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw350,pw17,pw102] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_1010010111 : RayRectangle := box_101001011.half true true

private def box_10100101110 : RayRectangle := box_1010010111.half false false

private def box_101001011100 : RayRectangle := box_10100101110.half true false

private def pw659 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (32731829/33554432:ℚ) (9614234477748,9614234477754) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (17003189/33554432:ℚ) (3404772889602,3404772889630) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (19696971/33554432:ℚ) (4298512741527,4298512741554) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (31683253/33554432:ℚ) (9130667635074,9130667635082) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw643,pw659,![pw660,pw661,pw662,pw663]⟩

private def pw664 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (16374957/16777216:ℚ) (9622655253702,9622655253707) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (9034925/16777216:ℚ) (3749466339785,3749466339812) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (10363731/16777216:ℚ) (4660364432275,4660364432302) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (15850669/16777216:ℚ) (9138929588974,9138929588982) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw664,pw643,![pw665,pw666,pw667,pw668]⟩

private def pw669 := cornerPower qLo qHi (8309847/8388608:ℚ) (9851596381852,9851596381856) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (4377687/8388608:ℚ) (3567261607256,3567261607284) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (5059497/8388608:ℚ) (4487142692901,4487142692929) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (7785559/8388608:ℚ) (8884787729837,8884787729847) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw664,pw659,![pw669,pw670,pw671,pw672]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (19/32:ℚ) pw159.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((19/32:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw159 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap72Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw32.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001011100 : Fin 3 → ℚ := ![(11331/262144:ℚ), (28183/524288:ℚ), (-953271/1048576:ℚ)]

private def mixed_101001011100 : ℚ := (349/16384:ℚ)

private def form_101001011100 : CornerBilinear := cornerBilinearOf 2 shift_101001011100 mixed_101001011100

private theorem check_101001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001011100) (cross:=mixed_101001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001011100) (ps:=profiles) box_101001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt156 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw159,pw18,pw89] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_101001011101 : RayRectangle := box_10100101110.half true true

private theorem check_101001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001011101) (main:=2) ![(208817/524288:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(459345/1048576:ℚ), (192587/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101110 :=
  adaptiveCornerCheck_split box_10100101110 true check_101001011100 check_101001011101

private def box_10100101111 : RayRectangle := box_1010010111.half false true

private theorem check_10100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10100101111) (main:=2) ![(455371/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (421659/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010111 :=
  adaptiveCornerCheck_split box_1010010111 false check_10100101110 check_10100101111

private theorem check_101001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011 :=
  adaptiveCornerCheck_split box_101001011 true check_1010010110 check_1010010111

private theorem check_10100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101 :=
  adaptiveCornerCheck_split box_10100101 false check_101001010 check_101001011

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_split box_1010010 true check_10100100 check_10100101

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def box_101001100 : RayRectangle := box_10100110.half false false

private def pw673 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (31365377/33554432:ℚ) (8985900015723,8985900015733) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (22976769/33554432:ℚ) (5487007924982,5487007925008) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (25257727/33554432:ℚ) (6375084672129,6375084672152) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (33462529/33554432:ℚ) (9956623889098,9956623889102) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw673,pw121,![pw674,pw675,pw676,pw677]⟩

private def pw678 := cornerPower qLo qHi (16650199/16777216:ℚ) (9880271593606,9880271593609) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (10358743/16777216:ℚ) (4656809854348,4656809854375) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (11661353/16777216:ℚ) (5618520397723,5618520397747) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (15601623/16777216:ℚ) (8912391346674,8912391346684) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw673,pw138,![pw678,pw679,pw680,pw681]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw18.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001100 : Fin 3 → ℚ := ![(39107/1048576:ℚ), (72425/1048576:ℚ), (-943383/1048576:ℚ)]

private def mixed_101001100 : ℚ := (1571/131072:ℚ)

private def form_101001100 : CornerBilinear := cornerBilinearOf 2 shift_101001100 mixed_101001100

private theorem check_101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001100) (cross:=mixed_101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001100) (ps:=profiles) box_101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt151 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw17,pw111,pw183] (by decide +kernel) (gx:=gap73Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_101001101 : RayRectangle := box_10100110.half false true

private def box_1010011010 : RayRectangle := box_101001101.half true false

private def pw682 := cornerPower qLo qHi (32330857/33554432:ℚ) (9428233184988,9428233184994) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (21845097/33554432:ℚ) (5064883563444,5064883563471) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (24292247/33554432:ℚ) (5993188924659,5993188924682) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw673,pw673,![pw682,pw683,pw684,pw682]⟩

private def pw685 := cornerPower qLo qHi (33349199/33554432:ℚ) (9903230608164,9903230608167) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (22863439/33554432:ℚ) (5444174470267,5444174470292) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (25371057/33554432:ℚ) (6420481425160,6420481425182) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (31252047/33554432:ℚ) (8934493814052,8934493814062) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw121,pw673,![pw685,pw686,pw687,pw688]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw17.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap75Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw17.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011010 : Fin 3 → ℚ := ![(18637/524288:ℚ), (9507/131072:ℚ), (-15049599/16777216:ℚ)]

private def mixed_1010011010 : ℚ := (5/512:ℚ)

private def form_1010011010 : CornerBilinear := cornerBilinearOf 2 shift_1010011010 mixed_1010011010

private theorem check_1010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011010) (cross:=mixed_1010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011010) (ps:=profiles) box_1010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt161 pt148 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw31,pw357,pw102] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_1010011011 : RayRectangle := box_101001101.half true true

private def box_10100110110 : RayRectangle := box_1010011011.half false false

private def box_101001101100 : RayRectangle := box_10100110110.half true false

private def pw689 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (32815111/33554432:ℚ) (9653034996670,9653034996676) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (21280775/33554432:ℚ) (4859078666088,4859078666115) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (23807993/33554432:ℚ) (5804938544288,5804938544312) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (31766535/33554432:ℚ) (9168737080245,9168737080253) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw673,pw689,![pw690,pw691,pw692,pw693]⟩

private def pw694 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (8210003/8388608:ℚ) (9664647401042,9664647401047) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (5588563/8388608:ℚ) (5253259590627,5253259590653) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (6207917/8388608:ℚ) (6205484071208,6205484071230) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (7947859/8388608:ℚ) (9180131048396,9180131048404) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw694,pw673,![pw695,pw696,pw697,pw698]⟩

private def pw699 := cornerPower qLo qHi (16662035/16777216:ℚ) (9891405913124,9891405913128) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (10894867/16777216:ℚ) (5044553817894,5044553817920) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (12173805/16777216:ℚ) (6014851904218,6014851904242) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (15613459/16777216:ℚ) (8923110111953,8923110111963) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw694,pw689,![pw699,pw700,pw701,pw702]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (23/32:ℚ) pw17.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((23/32:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap77Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw642.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw642 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001101100 : Fin 3 → ℚ := ![(19445/524288:ℚ), (17861/262144:ℚ), (-15100683/16777216:ℚ)]

private def mixed_101001101100 : ℚ := (49/4096:ℚ)

private def form_101001101100 : CornerBilinear := cornerBilinearOf 2 shift_101001101100 mixed_101001101100

private theorem check_101001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001101100) (cross:=mixed_101001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001101100) (ps:=profiles) box_101001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt163 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw17,pw112,pw89] (by decide +kernel) (gx:=gap76Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_101001101101 : RayRectangle := box_10100110110.half true true

private theorem check_101001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001101101) (main:=2) ![(575753/1048576:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(310803/524288:ℚ), (134555/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110110 :=
  adaptiveCornerCheck_split box_10100110110 true check_101001101100 check_101001101101

private def box_10100110111 : RayRectangle := box_1010011011.half false true

private theorem check_10100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10100110111) (main:=2) ![(618193/1048576:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (18105/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011 :=
  adaptiveCornerCheck_split box_1010011011 false check_10100110110 check_10100110111

private theorem check_101001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101 :=
  adaptiveCornerCheck_split box_101001101 true check_1010011010 check_1010011011

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_split box_10100110 false check_101001100 check_101001101

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half true false

private def box_1010011100 : RayRectangle := box_101001110.half false false

private def box_10100111000 : RayRectangle := box_1010011100.half false false

private def box_101001110000 : RayRectangle := box_10100111000.half true false

private def pw703 := cornerPower qLo qHi (32769929/33554432:ℚ) (9631977851866,9631977851872) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (19138441/33554432:ℚ) (4106931503510,4106931503538) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (21756023/33554432:ℚ) (5032189651139,5032189651166) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (31721353/33554432:ℚ) (9148076458994,9148076459002) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw138,pw664,![pw703,pw704,pw705,pw706]⟩

private def pw707 := cornerPower qLo qHi (8197927/8388608:ℚ) (9642125871650,9642125871655) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (5052199/8388608:ℚ) (4476888485658,4476888485685) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (5695705/8388608:ℚ) (5413779723419,5413779723444) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (7935783/8388608:ℚ) (9158033314455,9158033314464) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw689,pw138,![pw707,pw708,pw709,pw710]⟩

private def pw711 := cornerPower qLo qHi (8319575/8388608:ℚ) (9869881795424,9869881795427) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (4911703/8388608:ℚ) (4281176181367,4281176181394) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (5574057/8388608:ℚ) (5231663983230,5231663983256) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (7795287/8388608:ℚ) (8902389585990,8902389586000) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw689,pw664,![pw711,pw712,pw713,pw714]⟩

private def gap78Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (21/32:ℚ) pw18.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((21/32:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap79Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw350.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw350 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001110000 : Fin 3 → ℚ := ![(10457/262144:ℚ), (32173/524288:ℚ), (-7587739/8388608:ℚ)]

private def mixed_101001110000 : ℚ := (263/16384:ℚ)

private def form_101001110000 : CornerBilinear := cornerBilinearOf 2 shift_101001110000 mixed_101001110000

private theorem check_101001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110000) (cross:=mixed_101001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110000) (ps:=profiles) box_101001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt166 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw18,pw17,pw89] (by decide +kernel) (gx:=gap78Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel) hx hy)

private def box_101001110001 : RayRectangle := box_10100111000.half true true

private theorem check_101001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001110001) (main:=2) ![(494319/1048576:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(134555/262144:ℚ), (459345/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111000 :=
  adaptiveCornerCheck_split box_10100111000 true check_101001110000 check_101001110001

private def box_10100111001 : RayRectangle := box_1010011100.half false true

private theorem check_10100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10100111001) (main:=2) ![(267227/524288:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(18105/32768:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_split box_1010011100 false check_10100111000 check_10100111001

private def box_1010011101 : RayRectangle := box_101001110.half false true

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010011101) (main:=2) ![(575753/1048576:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 false check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half true true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001111) (main:=2) ![(494319/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (421659/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 true check_101001110 check_101001111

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

private def pw715 := cornerPower qLo qHi (952059/1048576:ℚ) (8580901814424,8580901814436) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (820987/1048576:ℚ) (6785410500492,6785410500512) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (882949/1048576:ℚ) (7614824411087,7614824411104) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (1083131/1048576:ℚ) (10527323576500,10527323576506) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw121,pw160,![pw715,pw716,pw717,pw718]⟩

private def pw719 := cornerPower qLo qHi (15300941/16777216:ℚ) (8641690691188,8641690691199) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (16156339/16777216:ℚ) (9419832191544,9419832191551) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (17398093/16777216:ℚ) (10592866164176,10592866164183) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw160,pw0,![pw719,pw719,pw720,pw721]⟩

private def pw722 := cornerPower qLo qHi (32505543/33554432:ℚ) (9509100952165,9509100952171) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (28311239/33554432:ℚ) (7639131876738,7639131876755) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (30409017/33554432:ℚ) (8555527652525,8555527652537) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw160,pw160,![pw722,pw723,pw724,pw722]⟩

private def gap80Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw132.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101000 : Fin 3 → ℚ := ![(3259409/2097152:ℚ), (-3008421/2097152:ℚ), (-37189753/16777216:ℚ)]

private def mixed_10101000 : ℚ := (57177/32768:ℚ)

private def form_10101000 : CornerBilinear := cornerBilinearOf 2 shift_10101000 mixed_10101000

private theorem check_10101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101000) (cross:=mixed_10101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101000) (ps:=profiles) box_10101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt169 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw147,pw89,pw99] (by decide +kernel) (gx:=gap18Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def box_101010010 : RayRectangle := box_10101001.half false false

private def pw725 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (7871427/8388608:ℚ) (9040600902984,9040600902993) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (6822851/8388608:ℚ) (7207602109256,7207602109275) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (7332925/8388608:ℚ) (8080125920296,8080125920310) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (8395715/8388608:ℚ) (10013431453014,10013431453017) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw725,pw160,![pw726,pw727,pw728,pw729]⟩

private def pw730 := cornerPower qLo qHi (16701709/16777216:ℚ) (9928761641802,9928761641805) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (12507405/16777216:ℚ) (6278180251748,6278180251771) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (13706995/16777216:ℚ) (7258982170520,7258982170538) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (15653133/16777216:ℚ) (8959073834582,8959073834592) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw725,pw121,![pw730,pw731,pw732,pw733]⟩

private def gap81Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw112.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap82Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw112.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010010 : Fin 3 → ℚ := ![(34083/1048576:ℚ), (169549/2097152:ℚ), (-14944053/16777216:ℚ)]

private def mixed_101010010 : ℚ := (761/131072:ℚ)

private def form_101010010 : CornerBilinear := cornerBilinearOf 2 shift_101010010 mixed_101010010

private theorem check_101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010010) (cross:=mixed_101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010010) (ps:=profiles) box_101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt169 pt148 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw44,pw132,pw103] (by decide +kernel) (gx:=gap81Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private def box_101010011 : RayRectangle := box_10101001.half false true

private def box_1010100110 : RayRectangle := box_101010011.half true false

private def pw734 := cornerPower qLo qHi (32442797/33554432:ℚ) (9480024478165,9480024478171) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (26151341/33554432:ℚ) (6736253369305,6736253369326) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (28374611/33554432:ℚ) (7666251626901,7666251626918) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw725,pw725,![pw734,pw735,pw736,pw734]⟩

private def pw737 := cornerPower qLo qHi (16731171/16777216:ℚ) (9956535700340,9956535700343) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (13585443/16777216:ℚ) (7157220249242,7157220249262) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (14726109/16777216:ℚ) (8132809236506,8132809236521) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (15682595/16777216:ℚ) (8985815103364,8985815103373) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw160,pw725,![pw737,pw738,pw739,pw740]⟩

private def gap83Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw357.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw357 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap84Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw357.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw357 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100110 : Fin 3 → ℚ := ![(32801/1048576:ℚ), (87717/1048576:ℚ), (-14902663/16777216:ℚ)]

private def mixed_1010100110 : ℚ := (145/32768:ℚ)

private def form_1010100110 : CornerBilinear := cornerBilinearOf 2 shift_1010100110 mixed_1010100110

private theorem check_1010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100110) (cross:=mixed_1010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100110) (ps:=profiles) box_1010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt172 pt174 pt171 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw44,pw147,pw183] (by decide +kernel) (gx:=gap83Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel) hx hy)

private def box_1010100111 : RayRectangle := box_101010011.half true true

private def box_10101001110 : RayRectangle := box_1010100111.half false false

private def box_101010011100 : RayRectangle := box_10101001110.half true false

private def pw741 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (32922661/33554432:ℚ) (9703227092843,9703227092848) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (25582629/33554432:ℚ) (6505548787940,6505548787962) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (27894747/33554432:ℚ) (7461780625792,7461780625810) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (31874085/33554432:ℚ) (9217986228025,9217986228033) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw725,pw741,![pw742,pw743,pw744,pw745]⟩

private def pw746 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (32952565/33554432:ℚ) (9717199939326,9717199939331) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (26661109/33554432:ℚ) (6945557810772,6945557810792) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (28913419/33554432:ℚ) (7898260875769,7898260875784) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (31903989/33554432:ℚ) (9231697121105,9231697121113) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw746,pw725,![pw747,pw748,pw749,pw750]⟩

private def pw751 := cornerPower qLo qHi (33432331/33554432:ℚ) (9942386319721,9942386319724) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (26092299/33554432:ℚ) (6712164437772,6712164437793) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (28433653/33554432:ℚ) (7691550277619,7691550277636) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (31335179/33554432:ℚ) (8972191642707,8972191642717) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw746,pw741,![pw751,pw752,pw753,pw754]⟩

private def gap85Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw357.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw357 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap86Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw111.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw111 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010011100 : Fin 3 → ℚ := ![(4267/131072:ℚ), (10469/131072:ℚ), (-14954325/16777216:ℚ)]

private def mixed_101010011100 : ℚ := (49/8192:ℚ)

private def form_101010011100 : CornerBilinear := cornerBilinearOf 2 shift_101010011100 mixed_101010011100

private theorem check_101010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010011100) (cross:=mixed_101010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010011100) (ps:=profiles) box_101010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt174 pt176 pt177 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw357,pw132,pw89] (by decide +kernel) (gx:=gap85Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel) hx hy)

private def box_101010011101 : RayRectangle := box_10101001110.half true true

private theorem check_101010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010011101) (main:=2) ![(188043/262144:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(801257/1048576:ℚ), (709335/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001110 :=
  adaptiveCornerCheck_split box_10101001110 true check_101010011100 check_101010011101

private def box_10101001111 : RayRectangle := box_1010100111.half false true

private theorem check_10101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101001111) (main:=2) ![(798991/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_1010101000 : RayRectangle := box_101010100.half true false

private def pw755 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (31552077/33554432:ℚ) (9070823772231,9070823772240) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (29454925/33554432:ℚ) (8133994026837,8133994026851) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (31362483/33554432:ℚ) (8984585950663,8984585950673) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (33649229/33554432:ℚ) (10044814883006,10044814883009) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw160,pw755,![pw756,pw757,pw758,pw759]⟩

private def pw760 := cornerPower qLo qHi (31621945/33554432:ℚ) (9102680207631,9102680207639) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (33389767/33554432:ℚ) (9922331275423,9922331275427) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (33719097/33554432:ℚ) (10077892004841,10077892004844) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw755,pw0,![pw760,pw760,pw761,pw762]⟩

private def pw763 := cornerPower qLo qHi (4071511/4194304:ℚ) (9539973775124,9539973775130) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (3809367/4194304:ℚ) (8584941321713,8584941321724) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (4054953/4194304:ℚ) (9478554984190,9478554984197) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw755,pw755,![pw763,pw764,pw765,pw763]⟩

private def gap87Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw132.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap88Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw147.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101000 : Fin 3 → ℚ := ![(29345/1048576:ℚ), (97653/1048576:ℚ), (-1844819/2097152:ℚ)]

private def mixed_1010101000 : ℚ := (13/16384:ℚ)

private def form_1010101000 : CornerBilinear := cornerBilinearOf 2 shift_1010101000 mixed_1010101000

private theorem check_1010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101000) (cross:=mixed_1010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101000) (ps:=profiles) box_1010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt170 pt179 pt180 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw89,pw102,pw103] (by decide +kernel) (gx:=gap87Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private def box_1010101001 : RayRectangle := box_101010100.half true true

private def pw766 := cornerPower qLo qHi (16762697/16777216:ℚ) (9986287209276,9986287209279) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (14665545/16777216:ℚ) (8079859586009,8079859586023) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (15743159/16777216:ℚ) (9040878512994,9040878513003) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (15714121/16777216:ℚ) (9014462332139,9014462332148) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw755,pw160,![pw766,pw767,pw768,pw769]⟩

private def gap89Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw132.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101001 : Fin 3 → ℚ := ![(30965/1048576:ℚ), (46435/524288:ℚ), (-14830297/16777216:ℚ)]

private def mixed_1010101001 : ℚ := (5/2048:ℚ)

private def form_1010101001 : CornerBilinear := cornerBilinearOf 2 shift_1010101001 mixed_1010101001

private theorem check_1010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101001) (cross:=mixed_1010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101001) (ps:=profiles) box_1010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt179 pt171 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw147,pw89,pw183] (by decide +kernel) (gx:=gap87Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private theorem check_101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100 :=
  adaptiveCornerCheck_split box_101010100 true check_1010101000 check_1010101001

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def box_10101010100 : RayRectangle := box_1010101010.half false false

private def pw770 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (4016497/4194304:ℚ) (9336475459286,9336475459294) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (4241039/4194304:ℚ) (10177178988978,10177178988982) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (4147569/4194304:ℚ) (9823972114431,9823972114435) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw770,pw0,![pw771,pw771,pw772,pw773]⟩

private def pw774 := cornerPower qLo qHi (16541047/16777216:ℚ) (9777808875098,9777808875102) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (15492471/16777216:ℚ) (8813766871299,8813766871309) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (16489097/16777216:ℚ) (9729181167438,9729181167443) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (16016759/16777216:ℚ) (9291172563140,9291172563147) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw770,pw755,![pw774,pw775,pw776,pw777]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw147.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010100 : Fin 3 → ℚ := ![(14657/524288:ℚ), (97683/1048576:ℚ), (-14758087/16777216:ℚ)]

private def mixed_10101010100 : ℚ := (25/32768:ℚ)

private def form_10101010100 : CornerBilinear := cornerBilinearOf 2 shift_10101010100 mixed_10101010100

private theorem check_10101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010100) (cross:=mixed_10101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010100) (ps:=profiles) box_10101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt180 pt181 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw89,pw183,pw183] (by decide +kernel) (gx:=gap90Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def box_101010101010 : RayRectangle := box_10101010101.half true false

private def pw778 := cornerPower qLo qHi (32606649/33554432:ℚ) (9556022539893,9556022539899) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (31558073/33554432:ℚ) (9073556041703,9073556041712) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (33453639/33554432:ℚ) (9952431705011,9952431705015) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw770,pw770,![pw778,pw779,pw780,pw778]⟩

private def pw781 := cornerPower qLo qHi (4080251/4194304:ℚ) (9572452165432,9572452165438) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (4308357/4194304:ℚ) (10434403606379,10434403606385) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw781,pw781,pw782,pw781]⟩

private def pw783 := cornerPower qLo qHi (33116675/33554432:ℚ) (9794013457022,9794013457026) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (32068099/33554432:ℚ) (9307074847367,9307074847375) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (33992189/33554432:ℚ) (10207564579500,10207564579504) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw0,pw770,![pw783,pw784,pw785,pw784]⟩

private def gap91Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw89.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap92Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw89.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010101010 : Fin 3 → ℚ := ![(903/32768:ℚ), (49429/524288:ℚ), (-1842407/2097152:ℚ)]

private def mixed_101010101010 : ℚ := (3/8192:ℚ)

private def form_101010101010 : CornerBilinear := cornerBilinearOf 2 shift_101010101010 mixed_101010101010

private theorem check_101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101010) (cross:=mixed_101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101010) (ps:=profiles) box_101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt183 pt185 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw102,pw183,pw102] (by decide +kernel) (gx:=gap91Cap) (gy:=gap92Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) hp (by decide +kernel) hx hy)

private def box_101010101011 : RayRectangle := box_10101010101.half true true

private def box_1010101010110 : RayRectangle := box_101010101011.half false false

private def pw786 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (16430831/16777216:ℚ) (9674747911537,9674747911543) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (15906543/16777216:ℚ) (9190041697823,9190041697831) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (16861457/16777216:ℚ) (10079700216622,10079700216625) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (16168687/16777216:ℚ) (9431245534873,9431245534880) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw786,pw770,![pw787,pw788,pw789,pw790]⟩

private def pw791 := cornerPower qLo qHi (16668549/16777216:ℚ) (9897535714209,9897535714212) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (15619973/16777216:ℚ) (8929011264739,8929011264749) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (16623739/16777216:ℚ) (9855396980575,9855396980579) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (15882117/16777216:ℚ) (9167684473660,9167684473668) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw786,pw755,![pw791,pw792,pw793,pw794]⟩

private def gap93Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw89.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap94Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw147.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101010110 : Fin 3 → ℚ := ![(3705/131072:ℚ), (48285/524288:ℚ), (-230855/262144:ℚ)]

private def mixed_1010101010110 : ℚ := (9/8192:ℚ)

private def form_1010101010110 : CornerBilinear := cornerBilinearOf 2 shift_1010101010110 mixed_1010101010110

private theorem check_1010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101010110) (cross:=mixed_1010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101010110) (ps:=profiles) box_1010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt185 pt184 pt188 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw89,pw183,pw102] (by decide +kernel) (gx:=gap93Cap) (gy:=gap94Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) hp (by decide +kernel) hx hy)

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

private def pw795 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (16524171/16777216:ℚ) (9762002312933,9762002312937) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (14951307/16777216:ℚ) (8330811513818,8330811513832) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (15981685/16777216:ℚ) (9258945417476,9258945417484) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (15999883/16777216:ℚ) (9275661180329,9275661180337) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw755,pw795,![pw796,pw797,pw798,pw799]⟩

private def pw800 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (32827091/33554432:ℚ) (9658621141366,9658621141371) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (30729939/33554432:ℚ) (8699076407418,8699076407429) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (32708909/33554432:ℚ) (9603566328641,9603566328646) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (32302803/33554432:ℚ) (9415269853231,9415269853238) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw800,pw755,![pw801,pw802,pw803,pw804]⟩

private def pw805 := cornerPower qLo qHi (33303329/33554432:ℚ) (9881649962452,9881649962455) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (30157601/33554432:ℚ) (8443685983265,8443685983278) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (32232671/33554432:ℚ) (9382891718120,9382891718127) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (31730465/33554432:ℚ) (9152241768428,9152241768437) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw800,pw795,![pw805,pw806,pw807,pw808]⟩

private def gap95Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw147.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap96Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw68.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101011000 : Fin 3 → ℚ := ![(7621/262144:ℚ), (23537/262144:ℚ), (-1851389/2097152:ℚ)]

private def mixed_1010101011000 : ℚ := (1/512:ℚ)

private def form_1010101011000 : CornerBilinear := cornerBilinearOf 2 shift_1010101011000 mixed_1010101011000

private theorem check_1010101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101011000) (cross:=mixed_1010101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101011000) (ps:=profiles) box_1010101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt181 pt190 pt191 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw147,pw102,pw102] (by decide +kernel) (gx:=gap95Cap) (gy:=gap96Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) hp (by decide +kernel) hx hy)

private def box_1010101011001 : RayRectangle := box_101010101100.half false true

private theorem check_1010101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101011001) (main:=2) ![(971045/1048576:ℚ), (447885/524288:ℚ), (1:ℚ)] ![(997169/1048576:ℚ), (29585/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw809 := cornerPower qLo qHi (16491761/16777216:ℚ) (9731672623031,9731672623036) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (13870321/16777216:ℚ) (7396549792746,7396549792764) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (14965519/16777216:ℚ) (8343366118701,8343366118714) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (15967473/16777216:ℚ) (9245898732932,9245898732940) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw160,pw746,![pw809,pw810,pw811,pw812]⟩

private def pw813 := cornerPower qLo qHi (33015467/33554432:ℚ) (9746615538384,9746615538388) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (28821163/33554432:ℚ) (7858354713223,7858354713239) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (30947669/33554432:ℚ) (8796968338214,8796968338225) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (31966891/33554432:ℚ) (9260562037562,9260562037570) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw795,pw160,![pw813,pw814,pw815,pw816]⟩

private def pw817 := cornerPower qLo qHi (4186673/4194304:ℚ) (9971178981868,9971178981871) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (3531313/4194304:ℚ) (7613173920570,7613173920587) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (3808719/4194304:ℚ) (8582626823207,8582626823219) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (3924529/4194304:ℚ) (8999914610128,8999914610138) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw795,pw746,![pw817,pw818,pw819,pw820]⟩

private def gap97Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw132.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap98Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw44.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010110000 : Fin 3 → ℚ := ![(4025/131072:ℚ), (44573/524288:ℚ), (-14882475/16777216:ℚ)]

private def mixed_101010110000 : ℚ := (31/8192:ℚ)

private def form_101010110000 : CornerBilinear := cornerBilinearOf 2 shift_101010110000 mixed_101010110000

private theorem check_101010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010110000) (cross:=mixed_101010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010110000) (ps:=profiles) box_101010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt193 pt194 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw132,pw147,pw89] (by decide +kernel) (gx:=gap97Cap) (gy:=gap98Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) hp (by decide +kernel) hx hy)

private def box_101010110001 : RayRectangle := box_10101011000.half true true

private theorem check_101010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010110001) (main:=2) ![(423431/524288:ℚ), (188043/262144:ℚ), (1:ℚ)] ![(448621/524288:ℚ), (801257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011000 :=
  adaptiveCornerCheck_split box_10101011000 true check_101010110000 check_101010110001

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

private def box_1010110 : RayRectangle := box_101011.half true false

private def box_10101100 : RayRectangle := box_1010110.half false false

private def box_101011000 : RayRectangle := box_10101100.half true false

private def box_1010110000 : RayRectangle := box_101011000.half false false

private def box_10101100000 : RayRectangle := box_1010110000.half false false

private def box_101011000000 : RayRectangle := box_10101100000.half true false

private def pw821 := cornerPower qLo qHi (32866301/33554432:ℚ) (9676912679880,9676912679885) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (23429117/33554432:ℚ) (5659204743600,5659204743624) (by decide +kernel)

private def pw823 := cornerPower qLo qHi (25853955/33554432:ℚ) (6615245171482,6615245171503) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (31817725/33554432:ℚ) (9192165791021,9192165791029) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw121,pw694,![pw821,pw822,pw823,pw824]⟩

private def pw825 := cornerPower qLo qHi (4111735/4194304:ℚ) (9689785985008,9689785985013) (by decide +kernel)

private def pw826 := cornerPower qLo qHi (3063159/4194304:ℚ) (6076701326280,6076701326304) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (3359369/4194304:ℚ) (7034061109094,7034061109113) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (3980663/4194304:ℚ) (9204797331122,9204797331130) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw741,pw121,![pw825,pw826,pw827,pw828]⟩

private def pw829 := cornerPower qLo qHi (521495/524288:ℚ) (9915697141362,9915697141365) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (374039/524288:ℚ) (5855452283422,5855452283446) (by decide +kernel)

private def pw831 := cornerPower qLo qHi (412393/524288:ℚ) (6835243283229,6835243283249) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (488727/524288:ℚ) (8946495781977,8946495781987) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw741,pw694,![pw829,pw830,pw831,pw832]⟩

private def gap99Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw112.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap100Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw31.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000000 : Fin 3 → ℚ := ![(18175/524288:ℚ), (19469/262144:ℚ), (-15027039/16777216:ℚ)]

private def mixed_101011000000 : ℚ := (71/8192:ℚ)

private def form_101011000000 : CornerBilinear := cornerBilinearOf 2 shift_101011000000 mixed_101011000000

private theorem check_101011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000000) (cross:=mixed_101011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000000) (ps:=profiles) box_101011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt196 pt197 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw112,pw357,pw89] (by decide +kernel) (gx:=gap99Cap) (gy:=gap100Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) hp (by decide +kernel) hx hy)

private def box_101011000001 : RayRectangle := box_10101100000.half true true

private theorem check_101011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011000001) (main:=2) ![(165439/262144:ℚ), (575753/1048576:ℚ), (1:ℚ)] ![(709335/1048576:ℚ), (310803/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100000 :=
  adaptiveCornerCheck_split box_10101100000 true check_101011000000 check_101011000001

private def box_10101100001 : RayRectangle := box_1010110000.half false true

private theorem check_10101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101100001) (main:=2) ![(706421/1048576:ℚ), (575753/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_split box_1010110000 false check_10101100000 check_10101100001

private def box_1010110001 : RayRectangle := box_101011000.half false true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010110001) (main:=2) ![(188043/262144:ℚ), (575753/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 false check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half true true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011001) (main:=2) ![(165439/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (18105/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 true check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half false true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101101) (main:=2) ![(423431/524288:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 false check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half true true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010111) (main:=2) ![(165439/262144:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 true check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half true false

private def box_1011000000 : RayRectangle := box_101100000.half false false

private def box_10110000000 : RayRectangle := box_1011000000.half false false

private def box_101100000000 : RayRectangle := box_10110000000.half true false

private def pw833 := cornerPower qLo qHi (32702225/33554432:ℚ) (9600456073933,9600456073939) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (14876433/33554432:ℚ) (2754928192068,2754928192095) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (17629423/33554432:ℚ) (3605655991463,3605655991491) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (31653649/33554432:ℚ) (9117149292821,9117149292830) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw7,pw588,![pw833,pw834,pw835,pw836]⟩

private def pw837 := cornerPower qLo qHi (32715859/33554432:ℚ) (9606800754988,9606800754994) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (15938643/33554432:ℚ) (3073151172439,3073151172467) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (18664365/33554432:ℚ) (3946861858891,3946861858918) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (31667283/33554432:ℚ) (9123374191265,9123374191274) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw659,pw7,![pw837,pw838,pw839,pw840]⟩

private def pw841 := cornerPower qLo qHi (33208661/33554432:ℚ) (9837166084157,9837166084161) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (15382869/33554432:ℚ) (2905047980885,2905047980912) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (18171563/33554432:ℚ) (3782972466107,3782972466135) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (31111509/33554432:ℚ) (8870897448176,8870897448186) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw659,pw588,![pw841,pw842,pw843,pw844]⟩

private def gap101Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (17/32:ℚ) pw16.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap102Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-15/32:ℚ) pw191.cert.values.hi

private theorem gap102 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap102Cap:ℝ) :=
  momentBlendGap_rational_separated pw191 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100000000 : Fin 3 → ℚ := ![(12421/262144:ℚ), (5891/131072:ℚ), (-15332893/16777216:ℚ)]

private def mixed_101100000000 : ℚ := (233/8192:ℚ)

private def form_101100000000 : CornerBilinear := cornerBilinearOf 2 shift_101100000000 mixed_101100000000

private theorem check_101100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000000) (cross:=mixed_101100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000000) (ps:=profiles) box_101100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt199 pt200 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw16,pw159,pw89] (by decide +kernel) (gx:=gap101Cap) (gy:=gap102Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) hp (by decide +kernel) hx hy)

private def box_101100000001 : RayRectangle := box_10110000000.half true true

private theorem check_101100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100000001) (main:=2) ![(345901/1048576:ℚ), (4365/16384:ℚ), (1:ℚ)] ![(192587/524288:ℚ), (157965/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000000 :=
  adaptiveCornerCheck_split box_10110000000 true check_101100000000 check_101100000001

private def box_10110000001 : RayRectangle := box_1011000000.half false true

private theorem check_10110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10110000001) (main:=2) ![(190567/524288:ℚ), (4365/16384:ℚ), (1:ℚ)] ![(421659/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_split box_1011000000 false check_10110000000 check_10110000001

private def box_1011000001 : RayRectangle := box_101100000.half false true

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1011000001) (main:=2) ![(208817/524288:ℚ), (4365/16384:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 false check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half true true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100001) (main:=2) ![(345901/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (283237/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 true check_101100000 check_101100001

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

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def box_110000000000000 : RayRectangle := box_11000000000000.half false false

private def box_1100000000000000 : RayRectangle := box_110000000000000.half true false

private def box_11000000000000000 : RayRectangle := box_1100000000000000.half false false

private def pw845 := cornerPower qLo qHi (33294413/33554432:ℚ) (9877457232798,9877457232802) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (260019/33554432:ℚ) (4513865672,4513865675) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (391091/33554432:ℚ) (8620238329,8620238332) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (33163341/33554432:ℚ) (9815896739173,9815896739177) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw277,pw3,![pw845,pw846,pw847,pw848]⟩

private def pw849 := cornerPower qLo qHi (33437161/33554432:ℚ) (9944663033566,9944663033570) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (379415/33554432:ℚ) (8215914218,8215914221) (by decide +kernel)

private def pw851 := cornerPower qLo qHi (248343/33554432:ℚ) (4196851663,4196851666) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (33043945/33554432:ℚ) (9759943827555,9759943827560) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw277,pw264,![pw849,pw850,pw851,pw852]⟩

private def gap103Cap : ℚ := 4*(pw302.cert.values.hi)

private theorem gap103 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap103Cap:ℝ) :=
  momentBlendGap_rational_uniform pw302 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000000000 : Fin 3 → ℚ := ![(-33315/32768:ℚ), (-67961/131072:ℚ), (-16385031/16777216:ℚ)]

private def mixed_11000000000000000 : ℚ := (56285/512:ℚ)

private def form_11000000000000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000000 mixed_11000000000000000

private theorem check_11000000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000000) (cross:=mixed_11000000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000000) (ps:=profiles) box_11000000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt63 pt202 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap103Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_11000000000000001 : RayRectangle := box_1100000000000000.half false true

private def box_110000000000000010 : RayRectangle := box_11000000000000001.half true false

private def pw853 := cornerPower qLo qHi (8344373/8388608:ℚ) (9916550393159,9916550393162) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (77003/8388608:ℚ) (5903947933,5903947936) (by decide +kernel)

private def pw855 := cornerPower qLo qHi (8278837/8388608:ℚ) (9793391444976,9793391444981) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw277,pw277,![pw853,pw854,pw854,pw855]⟩

private def pw856 := cornerPower qLo qHi (33442631/33554432:ℚ) (9947241656093,9947241656097) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (242873/33554432:ℚ) (4051284805,4051284808) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (373945/33554432:ℚ) (8028971360,8028971364) (by decide +kernel)

private def pw859 := cornerPower qLo qHi (33049415/33554432:ℚ) (9762504669481,9762504669485) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw264,pw277,![pw856,pw857,pw858,pw859]⟩

private def gap104Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw303.cert.values.hi

private theorem gap104 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap104Cap:ℝ) :=
  momentBlendGap_rational_separated pw303 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000000010 : Fin 3 → ℚ := ![(-1497/8192:ℚ), (-7479/16384:ℚ), (-16439685/16777216:ℚ)]

private def mixed_110000000000000010 : ℚ := (12373/256:ℚ)

private def form_110000000000000010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000000010 mixed_110000000000000010

private theorem check_110000000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000010) (cross:=mixed_110000000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000010) (ps:=profiles) box_110000000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt202 pt204 pt94 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap104Cap) (gy:=gap103Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) hp (by decide +kernel) hx hy)

private def box_110000000000000011 : RayRectangle := box_11000000000000001.half true true

private def pw860 := cornerPower qLo qHi (33507365/33554432:ℚ) (9977776760299,9977776760302) (by decide +kernel)

private def pw861 := cornerPower qLo qHi (309211/33554432:ℚ) (5940415516,5940415519) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (32983077/33554432:ℚ) (9731464525105,9731464525110) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw264,pw264,![pw860,pw861,pw861,pw862]⟩

private def shift_110000000000000011 : Fin 3 → ℚ := ![(2731/32768:ℚ), (2733/16384:ℚ), (-16480533/16777216:ℚ)]

private def mixed_110000000000000011 : ℚ := (-5065/256:ℚ)

private def form_110000000000000011 : CornerBilinear := cornerBilinearOf 2 shift_110000000000000011 mixed_110000000000000011

private theorem check_110000000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000011) (cross:=mixed_110000000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000011) (ps:=profiles) box_110000000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt204 pt203 pt205 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap104Cap) (gy:=gap104Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) hp (by decide +kernel) hx hy)

private theorem check_11000000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000001 :=
  adaptiveCornerCheck_split box_11000000000000001 true check_110000000000000010 check_110000000000000011

private theorem check_1100000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000000 :=
  adaptiveCornerCheck_split box_1100000000000000 false check_11000000000000000 check_11000000000000001

private def box_1100000000000001 : RayRectangle := box_110000000000000.half true true

private def box_11000000000000010 : RayRectangle := box_1100000000000001.half false false

private def box_110000000000000100 : RayRectangle := box_11000000000000010.half false false

private def pw863 := cornerPower qLo qHi (8349983/8388608:ℚ) (9927119399275,9927119399278) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (104161/8388608:ℚ) (9529840436,9529840440) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (55009/8388608:ℚ) (3464342903,3464342906) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (8268063/8388608:ℚ) (9773198745736,9773198745740) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw302,pw264,![pw863,pw864,pw865,pw866]⟩

private def pw867 := cornerPower qLo qHi (16748319/16777216:ℚ) (9972714434290,9972714434293) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (291041/16777216:ℚ) (16190205381,16190205384) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (61665/16777216:ℚ) (1383954014,1383954017) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (16453407/16777216:ℚ) (9695825483397,9695825483402) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw302,pw251,![pw867,pw868,pw869,pw870]⟩

private def gap105Cap : ℚ := 4*(pw448.cert.values.hi)

private theorem gap105 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap105Cap:ℝ) :=
  momentBlendGap_rational_uniform pw448 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000000100 : Fin 3 → ℚ := ![(-67/32768:ℚ), (40183/131072:ℚ), (-16493175/16777216:ℚ)]

private def mixed_110000000000000100 : ℚ := (-5817/256:ℚ)

private def form_110000000000000100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000000100 mixed_110000000000000100

private theorem check_110000000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000100) (cross:=mixed_110000000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000100) (ps:=profiles) box_110000000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt64 pt207 pt208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap105Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_110000000000000101 : RayRectangle := box_11000000000000010.half false true

private def box_1100000000000001010 : RayRectangle := box_110000000000000101.half true false

private def pw871 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (33451135/33554432:ℚ) (9951251031967,9951251031970) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (496513/33554432:ℚ) (12583605009,12583605012) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (168833/33554432:ℚ) (2276630165,2276630168) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (32992383/33554432:ℚ) (9735816685684,9735816685689) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw302,pw871,![pw872,pw873,pw874,pw875]⟩

private def pw876 := cornerPower qLo qHi (16745599/16777216:ℚ) (9970147531484,9970147531487) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (228225/16777216:ℚ) (11012721306,11012721310) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (97153/16777216:ℚ) (2844598407,2844598410) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (16483455/16777216:ℚ) (9723905371079,9723905371084) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw277,pw871,![pw876,pw877,pw878,pw879]⟩

private def gap106Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (1/256:ℚ) pw449.cert.values.hi

private theorem gap106 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap106Cap:ℝ) :=
  momentBlendGap_rational_separated pw449 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap107Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw278.cert.values.hi

private theorem gap107 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap107Cap:ℝ) :=
  momentBlendGap_rational_separated pw278 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000001010 : Fin 3 → ℚ := ![(1207/32768:ℚ), (17167/65536:ℚ), (-16488749/16777216:ℚ)]

private def mixed_1100000000000001010 : ℚ := (-1417/64:ℚ)

private def form_1100000000000001010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000001010 mixed_1100000000000001010

private theorem check_1100000000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000001010) (cross:=mixed_1100000000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000001010) (ps:=profiles) box_1100000000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt207 pt209 pt203 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap106Cap) (gy:=gap107Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) hp (by decide +kernel) hx hy)

private def box_1100000000000001011 : RayRectangle := box_110000000000000101.half true true

private theorem check_1100000000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000000001011) (main:=2) ![(3/65536:ℚ), (213/262144:ℚ), (1:ℚ)] ![(81/524288:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000101 :=
  adaptiveCornerCheck_split box_110000000000000101 true check_1100000000000001010 check_1100000000000001011

private theorem check_11000000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000010 :=
  adaptiveCornerCheck_split box_11000000000000010 false check_110000000000000100 check_110000000000000101

private def box_11000000000000011 : RayRectangle := box_1100000000000001.half false true

private theorem check_11000000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000000011) (main:=2) ![(147/1048576:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(121/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001 :=
  adaptiveCornerCheck_split box_1100000000000001 false check_11000000000000010 check_11000000000000011

private theorem check_110000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_split box_110000000000000 true check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def box_1100000000000010 : RayRectangle := box_110000000000001.half true false

private def box_11000000000000100 : RayRectangle := box_1100000000000010.half true false

private def box_110000000000001000 : RayRectangle := box_11000000000000100.half true false

private def pw880 := cornerPower qLo qHi (16704023/16777216:ℚ) (9930942031476,9930942031479) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (105961/16777216:ℚ) (3264058499,3264058502) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (204265/16777216:ℚ) (9237366655,9237366658) (by decide +kernel)

private def pw883 := cornerPower qLo qHi (16540183/16777216:ℚ) (9776999397848,9776999397853) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw264,pw302,![pw880,pw881,pw882,pw883]⟩

private def pw884 := cornerPower qLo qHi (16756873/16777216:ℚ) (9980788555459,9980788555462) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (53111/16777216:ℚ) (1092270222,1092270225) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (282487/16777216:ℚ) (15442515557,15442515560) (by decide +kernel)

private def pw887 := cornerPower qLo qHi (16461961/16777216:ℚ) (9703816153759,9703816153764) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw251,pw302,![pw884,pw885,pw886,pw887]⟩

private def shift_110000000000001000 : Fin 3 → ℚ := ![(32149/131072:ℚ), (107/1024:ℚ), (-8247893/8388608:ℚ)]

private def mixed_110000000000001000 : ℚ := (-6777/256:ℚ)

private def form_110000000000001000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000001000 mixed_110000000000001000

private theorem check_110000000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000001000) (cross:=mixed_110000000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000001000) (ps:=profiles) box_110000000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt211 pt95 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap40Cap) (gy:=gap105Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) hp (by decide +kernel) hx hy)

private def box_110000000000001001 : RayRectangle := box_11000000000000100.half true true

private def box_1100000000000010010 : RayRectangle := box_110000000000001001.half false false

private def pw888 := cornerPower qLo qHi (16732079/16777216:ℚ) (9957392133848,9957392133851) (by decide +kernel)

private def pw889 := cornerPower qLo qHi (77905/16777216:ℚ) (2004645149,2004645152) (by decide +kernel)

private def pw890 := cornerPower qLo qHi (241745/16777216:ℚ) (12064509027,12064509031) (by decide +kernel)

private def pw891 := cornerPower qLo qHi (16502703/16777216:ℚ) (9741908390753,9741908390757) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw871,pw302,![pw888,pw889,pw890,pw891]⟩

private def pw892 := cornerPower qLo qHi (16750923/16777216:ℚ) (9975172094731,9975172094734) (by decide +kernel)

private def pw893 := cornerPower qLo qHi (91829/16777216:ℚ) (2601518080,2601518083) (by decide +kernel)

private def pw894 := cornerPower qLo qHi (222901/16777216:ℚ) (10608326627,10608326630) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (16488779/16777216:ℚ) (9728883779685,9728883779690) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw871,pw277,![pw892,pw893,pw894,pw895]⟩

private def shift_1100000000000010010 : Fin 3 → ℚ := ![(12527/65536:ℚ), (4389/32768:ℚ), (-16490227/16777216:ℚ)]

private def mixed_1100000000000010010 : ℚ := (-3103/128:ℚ)

private def form_1100000000000010010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000010010 mixed_1100000000000010010

private theorem check_1100000000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000010010) (cross:=mixed_1100000000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000010010) (ps:=profiles) box_1100000000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt211 pt205 pt213 pt214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw98,pw98,pw102] (by decide +kernel) (gx:=gap107Cap) (gy:=gap106Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) hp (by decide +kernel) hx hy)

private def box_1100000000000010011 : RayRectangle := box_110000000000001001.half false true

private theorem check_1100000000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000000010011) (main:=2) ![(213/262144:ℚ), (3/65536:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001001 :=
  adaptiveCornerCheck_split box_110000000000001001 false check_1100000000000010010 check_1100000000000010011

private theorem check_11000000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000100 :=
  adaptiveCornerCheck_split box_11000000000000100 true check_110000000000001000 check_110000000000001001

private def box_11000000000000101 : RayRectangle := box_1100000000000010.half true true

private theorem check_11000000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000000101) (main:=2) ![⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9722829208411,9722829208416),
    (9862225117251,9862225117256),
    (9931282074175,9931282074179)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010 :=
  adaptiveCornerCheck_split box_1100000000000010 true check_11000000000000100 check_11000000000000101

private def box_1100000000000011 : RayRectangle := box_110000000000001.half true true

private theorem check_1100000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000000011) (main:=2) ![(445/1048576:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_split box_110000000000001 true check_1100000000000010 check_1100000000000011

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000001) (main:=2) ![(0:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000001) (main:=2) ![(1351/1048576:ℚ), (0:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000001) (main:=2) ![(0:ℚ), (1/256:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001) (main:=2) ![(1/256:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000001) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000001) (main:=2) ![(97/8192:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

def weights : Fin 6 → Fin 4 → ℚ := ![![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)], ![(4007337509/8388608000:ℚ), (3755753653/8388608000:ℚ), (312758419/4194304000:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)], ![(1002374361/2097152000:ℚ), (3793431041/8388608000:ℚ), (117135903/1677721600:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4051225827/8388608000:ℚ), (3751702563/8388608000:ℚ), (58567961/838860800:ℚ)]]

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


end HlawkaLowerHigh8QuadraticMixedChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(259/3960:ℚ), (1181/2640:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(259/4000:ℚ), (3543/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (3581/7920:ℚ), (3859/7920:ℚ), (0:ℚ)], ![(3/50:ℚ), (3581/8000:ℚ), (3859/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(3859/7920:ℚ), (1181/2640:ℚ), (259/3960:ℚ)], ![(4007337509/8388608000:ℚ), (3755753653/8388608000:ℚ), (312758419/4194304000:ℚ)], ![(3859/7920:ℚ), (3581/7920:ℚ), (2/33:ℚ)], ![(1002374361/2097152000:ℚ), (3793431041/8388608000:ℚ), (117135903/1677721600:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4051225827/8388608000:ℚ), (3751702563/8388608000:ℚ), (58567961/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh8QuadraticMixedChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

