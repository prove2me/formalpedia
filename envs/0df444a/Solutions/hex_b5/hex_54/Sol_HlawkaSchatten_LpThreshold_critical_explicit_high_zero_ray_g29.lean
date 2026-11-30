-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g29
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:58:02.691058+00:00
-- url     : https://prove2.me/submissions/09ec5a29-15b2-4482-af9e-5b07a27996c2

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

namespace HlawkaExplicitHighZeroBox1001110Ray2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(972356107/2097152000:ℚ), (1692397807/4194304000:ℚ), (557193979/4194304000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(3888204883/8388608000:ℚ), (1785534403/4194304000:ℚ), (929334311/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3980731979/8388608000:ℚ), (3385984359/8388608000:ℚ), (510945831/4194304000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3980644919/8388608000:ℚ), (347862877/838860800:ℚ), (929334311/8388608000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (1504527/4194304:ℚ) (1969154198766,1969154198790) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2689777/4194304:ℚ) (4945287938223,4945287938249) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (5698831/4194304:ℚ) (16255469490865,16255469490921) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1869243/8388608:ℚ) (925904495685,925904495703) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2325061/8388608:ℚ) (1308491337405,1308491337426) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (14452155/8388608:ℚ) (23682952131229,23682952131369) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (10650873/16777216:ℚ) (4866670203923,4866670203949) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (6126343/16777216:ℚ) (2025580209824,2025580209849) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (2262265/16777216:ℚ) (417640883837,417640883849) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (19039481/16777216:ℚ) (12219973031818,12219973031837) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-438461/4194304:ℚ), (1189889/16777216:ℚ), (-3447515/4194304:ℚ)]

private def mixed_000 : ℚ := (-1762553/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw18,pw19] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw20 := cornerPower qLo qHi (16242557/33554432:ℚ) (3166543517642,3166543517670) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (534659/33554432:ℚ) (14149975595,14149975599) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (49796989/33554432:ℚ) (18695921683147,18695921683228) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw20,pw21,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (3826777/8388608:ℚ) (2882403926556,2882403926583) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (4561831/8388608:ℚ) (3808000950066,3808000950094) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (12215385/8388608:ℚ) (18142337226913,18142337226989) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1433859/2097152:ℚ) (5473756882346,5473756882371) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (385283/2097152:ℚ) (681875749782,681875749798) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (663293/2097152:ℚ) (1613015060590,1613015060613) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (2482435/2097152:ℚ) (13064575304734,13064575304761) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw26,pw27,pw28,pw29]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(1410185/4194304:ℚ), (188493/2097152:ℚ), (-3449791/4194304:ℚ)]

private def mixed_0010 : ℚ := (1130949/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw31,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (19234971/33554432:ℚ) (4139811514760,4139811514788) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (2457755/33554432:ℚ) (158756916042,158756916050) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (5930853/33554432:ℚ) (641365128675,641365128690) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (44400795/33554432:ℚ) (15588208038204,15588208038254) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (6622417/8388608:ℚ) (6874902583412,6874902583432) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (1766191/8388608:ℚ) (846314116314,846314116331) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (330961/8388608:ℚ) (59545701181,59545701186) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (8719569/8388608:ℚ) (10632502231385,10632502231392) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-496809/2097152:ℚ), (-1061597/8388608:ℚ), (-7450187/8388608:ℚ)]

private def mixed_00110 : ℚ := (-548877/524288:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw18,pw45,pw46] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw47 := cornerPower qLo qHi (24425439/33554432:ℚ) (6045354353514,6045354353538) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (740385/33554432:ℚ) (23704939200,23704939204) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (41202655/33554432:ℚ) (13846484462802,13846484462836) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw47,pw48,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (6808655/8388608:ℚ) (7183847633454,7183847633473) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (517199/8388608:ℚ) (120821521550,120821521557) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1579953/8388608:ℚ) (709299580253,709299580269) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (8905807/8388608:ℚ) (10994682214748,10994682214758) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw50,pw51,pw52,pw53]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2282715/4194304:ℚ), (-24643/1048576:ℚ), (-1843785/2097152:ℚ)]

private def mixed_001110 : ℚ := (112199/131072:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw54,pw55] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw56 := cornerPower qLo qHi (25655031/33554432:ℚ) (6534754481338,6534754481359) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (489207/33554432:ℚ) (12291394290,12291394293) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (3705097/33554432:ℚ) (304277363689,304277363700) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (38237943/33554432:ℚ) (12300934627366,12300934627386) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (7373027/8388608:ℚ) (8150274598055,8150274598069) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (1015581/8388608:ℚ) (352069564544,352069564555) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32995/8388608:ℚ) (1540926744,1540926747) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (8421603/8388608:ℚ) (10062413176504,10062413176508) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw65.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-113161/262144:ℚ), (-1415621/4194304:ℚ), (-3929333/4194304:ℚ)]

private def mixed_0011110 : ℚ := (-110803/32768:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw67,pw65,pw68] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw69 := cornerPower qLo qHi (28520533/33554432:ℚ) (7728833016914,7728833016930) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (839595/33554432:ℚ) (28933247742,28933247747) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (36909141/33554432:ℚ) (11630333314577,11630333314592) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw69,pw70,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (7434713/8388608:ℚ) (8258615445120,8258615445134) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (94681/8388608:ℚ) (8192211018,8192211021) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (953895/8388608:ℚ) (318783123551,318783123561) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (8483289/8388608:ℚ) (10179482055170,10179482055174) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw72,pw73,pw74,pw75]⟩

private def gap6Cap : ℚ := 4*(pw64.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(1240103/2097152:ℚ), (-50885/262144:ℚ), (-3866467/4194304:ℚ)]

private def mixed_00111110 : ℚ := (180635/131072:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw76,pw67,pw77] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def pw78 := cornerPower qLo qHi (8154437/8388608:ℚ) (9561178589334,9561178589340) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (234171/8388608:ℚ) (34412780790,34412780794) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw78,pw79,pw79,pw78]⟩

private def pw80 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_00111111 : Fin 3 → ℚ := ![(-128561/262144:ℚ), (-48859/131072:ℚ), (-3960133/4194304:ℚ)]

private def mixed_00111111 : ℚ := (-1907321/262144:ℚ)

private def form_00111111 : CornerBilinear := cornerBilinearOf 2 shift_00111111 mixed_00111111

private theorem check_00111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111) (cross:=mixed_00111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111) (ps:=profiles) box_00111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw65,pw65,pw81] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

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

private def pw82 := cornerPower qLo qHi (9148155/16777216:ℚ) (3824216421320,3824216421348) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (16017669/16777216:ℚ) (9292009251035,9292009251043) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (17536763/16777216:ℚ) (10726995409549,10726995409557) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw82,pw83,pw82,pw84]⟩

private def pw85 := cornerPower qLo qHi (27737841/33554432:ℚ) (7395366119172,7395366119190) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (22593807/33554432:ℚ) (5342765154992,5342765155018) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (10960625/33554432:ℚ) (1697632279076,1697632279100) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw85,pw86,pw87,pw85]⟩

private def gap7Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-438461/4194304:ℚ), (13879/65536:ℚ), (-3447515/4194304:ℚ)]

private def mixed_0100 : ℚ := (-176001/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt16 pt3 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw89,pw32,pw90] (by decide +kernel) (gx:=gap0Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def pw91 := cornerPower qLo qHi (25072671/33554432:ℚ) (6301212435595,6301212435617) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (42036193/33554432:ℚ) (14293079348239,14293079348276) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw91,pw92,pw91,pw91]⟩

private def pw93 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (11375783/16777216:ℚ) (5402013329590,5402013329616) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (13790041/16777216:ℚ) (7328811753941,7328811753959) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (7181479/16777216:ℚ) (2605744363380,2605744363406) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (15570087/16777216:ℚ) (8883855342199,8883855342209) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw93,pw7,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (29445155/33554432:ℚ) (8129718227196,8129718227210) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (37663709/33554432:ℚ) (12009436528459,12009436528477) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (21056547/33554432:ℚ) (4778181576451,4778181576478) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw93,pw0,![pw98,pw99,pw100,pw100]⟩

private def pw101 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw101.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_01010 : Fin 3 → ℚ := ![(-85931/1048576:ℚ), (1943335/8388608:ℚ), (-12894845/16777216:ℚ)]

private def mixed_01010 : ℚ := (20693/524288:ℚ)

private def form_01010 : CornerBilinear := cornerBilinearOf 2 shift_01010 mixed_01010

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010) (cross:=mixed_01010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010) (ps:=profiles) box_01010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw102,pw101,pw103] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw104 := cornerPower qLo qHi (6579711/8388608:ℚ) (6804767184560,6804767184580) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (8100353/8388608:ℚ) (9460864675689,9460864675695) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (4482559/8388608:ℚ) (3703654336403,3703654336431) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw93,pw93,![pw104,pw105,pw106,pw104]⟩

private def pw107 := cornerPower qLo qHi (7706787/8388608:ℚ) (8742731847333,8742731847344) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (6973277/8388608:ℚ) (7461085744641,7461085744659) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3512483/8388608:ℚ) (2516310569067,2516310569093) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (5609635/8388608:ℚ) (5284688686988,5284688687013) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw7,pw93,![pw107,pw108,pw109,pw110]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw111 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_010110 : Fin 3 → ℚ := ![(-1747913/4194304:ℚ), (2060939/4194304:ℚ), (-16666445/16777216:ℚ)]

private def mixed_010110 : ℚ := (477971/1048576:ℚ)

private def form_010110 : CornerBilinear := cornerBilinearOf 2 shift_010110 mixed_010110

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110) (cross:=mixed_010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110) (ps:=profiles) box_010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt17 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw89,pw32,pw111] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half false false

private def pw112 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (28556269/33554432:ℚ) (7744187681004,7744187681021) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (30163987/33554432:ℚ) (8446520050078,8446520050091) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (15973357/33554432:ℚ) (3083766483225,3083766483253) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (24361965/33554432:ℚ) (6020473578367,6020473578391) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw112,pw93,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (7918119/8388608:ℚ) (9125745580410,9125745580419) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (8859097/8388608:ℚ) (10903424194632,10903424194641) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (4772391/8388608:ℚ) (4090319967211,4090319967238) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw112,pw0,![pw117,pw118,pw119,pw119]⟩

private def pw120 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw120.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw101.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101110 : Fin 3 → ℚ := ![(-170585/2097152:ℚ), (1128617/4194304:ℚ), (-13769117/16777216:ℚ)]

private def mixed_0101110 : ℚ := (1263/65536:ℚ)

private def form_0101110 : CornerBilinear := cornerBilinearOf 2 shift_0101110 mixed_0101110

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101110) (cross:=mixed_0101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101110) (ps:=profiles) box_0101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw81,pw17,pw44] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0101111 : RayRectangle := box_010111.half false true

private theorem check_0101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted (r:=box_0101111) (main:=2) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw121 := cornerPower qLo qHi (12149771/16777216:ℚ) (5996041733749,5996041733772) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (8821749/16777216:ℚ) (3610219669268,3610219669295) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (3761163/16777216:ℚ) (934822017865,934822017883) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (16344075/16777216:ℚ) (9593907793343,9593907793349) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (14752737/16777216:ℚ) (8156129834455,8156129834469) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (6218783/16777216:ℚ) (2074236111809,2074236111834) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2169825/16777216:ℚ) (390917793383,390917793394) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw125,pw126,pw127,pw125]⟩

private def gap14Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-496809/2097152:ℚ), (145061/524288:ℚ), (-7450187/8388608:ℚ)]

private def mixed_011000 : ℚ := (-9005/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt25 pt8 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw128,pw43,pw77] (by decide +kernel) (gx:=gap3Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw129 := cornerPower qLo qHi (8115181/8388608:ℚ) (9488328489972,9488328489978) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (4467731/8388608:ℚ) (3684255064872,3684255064900) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (1823725/8388608:ℚ) (890424153695,890424153713) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (6018029/8388608:ℚ) (5907339686811,5907339686835) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw129,pw130,pw131,pw132]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011001 : Fin 3 → ℚ := ![(-1494677/4194304:ℚ), (1722103/4194304:ℚ), (-15461989/16777216:ℚ)]

private def mixed_011001 : ℚ := (483049/1048576:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt17 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw30,pw54,pw80] (by decide +kernel) (gx:=gap3Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw133 := cornerPower qLo qHi (27812743/33554432:ℚ) (7427042982766,7427042982784) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (9935993/33554432:ℚ) (1453068591480,1453068591502) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (2646919/33554432:ℚ) (178554876763,178554876771) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (32007047/33554432:ℚ) (9279006495165,9279006495172) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (15366573/16777216:ℚ) (8700515347315,8700515347327) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (3507795/16777216:ℚ) (836996548553,836996548569) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (686509/16777216:ℚ) (63089240527,63089240532) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw137,pw138,pw139,pw137]⟩

private def gap16Cap : ℚ := 4*(pw64.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_01101000 : Fin 3 → ℚ := ![(-113161/262144:ℚ), (938151/2097152:ℚ), (-3929333/4194304:ℚ)]

private def mixed_01101000 : ℚ := (82037/262144:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt28 pt12 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw140,pw141,pw103] (by decide +kernel) (gx:=gap5Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw142 := cornerPower qLo qHi (32059327/33554432:ℚ) (9303040039523,9303040039531) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (9883713/33554432:ℚ) (1440969296863,1440969296885) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2699199/33554432:ℚ) (184176743055,184176743063) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (27865023/33554432:ℚ) (7449182356123,7449182356141) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw142,pw143,pw144,pw145]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw65.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_01101001 : Fin 3 → ℚ := ![(-1189801/2097152:ℚ), (1137521/2097152:ℚ), (-7958351/8388608:ℚ)]

private def mixed_01101001 : ℚ := (183275/131072:ℚ)

private def form_01101001 : CornerBilinear := cornerBilinearOf 2 shift_01101001 mixed_01101001

private theorem check_01101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001) (cross:=mixed_01101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001) (ps:=profiles) box_01101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt26 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw18,pw146,pw89] (by decide +kernel) (gx:=gap5Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw147 := cornerPower qLo qHi (978033/1048576:ℚ) (8954896751683,8954896751693) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (70543/1048576:ℚ) (138737084363,138737084370) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (5007/1048576:ℚ) (2095398633,2095398636) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1043569/1048576:ℚ) (9924423060175,9924423060179) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw64,pw3,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (8039207/8388608:ℚ) (9347923313365,9347923313372) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (1397977/8388608:ℚ) (584249341157,584249341171) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (174887/8388608:ℚ) (21666323514,21666323518) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (7514919/8388608:ℚ) (8400271462099,8400271462112) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw64,pw42,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw76.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw156 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_011010100 : Fin 3 → ℚ := ![(-189093/262144:ℚ), (809323/1048576:ℚ), (-4081197/4194304:ℚ)]

private def mixed_011010100 : ℚ := (190633/65536:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt29 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw67,pw76,pw156] (by decide +kernel) (gx:=gap18Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw157 := cornerPower qLo qHi (31654979/33554432:ℚ) (9117756464147,9117756464156) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (3996605/33554432:ℚ) (343084951038,343084951048) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (197699/33554432:ℚ) (2923729061,2923729064) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw64,pw64,![pw157,pw158,pw159,pw157]⟩

private def pw160 := cornerPower qLo qHi (32019521/33554432:ℚ) (9284738810872,9284738810879) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1534911/33554432:ℚ) (75279812366,75279812372) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (486335/33554432:ℚ) (12177220886,12177220889) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (33068097/33554432:ℚ) (9771252726975,9771252726980) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw155,pw3,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (32522653/33554432:ℚ) (9517035421484,9517035421490) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (3128931/33554432:ℚ) (232770370188,232770370197) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (16797/33554432:ℚ) (58722219,58722222) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (31474077/33554432:ℚ) (9035308255686,9035308255695) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw155,pw64,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw169 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw169.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := 4*(pw155.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw155 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(-198177/524288:ℚ), (400235/1048576:ℚ), (-7982385/8388608:ℚ)]

private def mixed_01101010100 : ℚ := (-145209/32768:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw65,pw169,pw80] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def pw170 := cornerPower qLo qHi (8082035/8388608:ℚ) (9426977412241,9426977412248) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (568717/8388608:ℚ) (140444853792,140444853799) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (44429/8388608:ℚ) (2469382240,2469382243) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw155,pw155,![pw170,pw171,pw172,pw170]⟩

private def pw173 := cornerPower qLo qHi (33170967/33554432:ℚ) (9819474544483,9819474544488) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (1432041/33554432:ℚ) (67441493597,67441493602) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (383465/33554432:ℚ) (8355347740,8355347744) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (32122391/33554432:ℚ) (9332061597390,9332061597398) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw3,pw155,![pw173,pw174,pw175,pw176]⟩

private def gap21Cap : ℚ := 4*(pw168.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw168 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw168.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw168 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010 : Fin 3 → ℚ := ![(-73939/524288:ℚ), (-28931/524288:ℚ), (-3960133/4194304:ℚ)]

private def mixed_011010101010 : ℚ := (-30575/2048:ℚ)

private def form_011010101010 : CornerBilinear := cornerBilinearOf 2 shift_011010101010 mixed_011010101010

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010) (cross:=mixed_011010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010) (ps:=profiles) box_011010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt36 pt15 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw141,pw169,pw80] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def pw177 := cornerPower qLo qHi (33452629/33554432:ℚ) (9951955468849,9951955468852) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (2198955/33554432:ℚ) (133089473018,133089473025) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (101803/33554432:ℚ) (1021130756,1021130760) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (31355477/33554432:ℚ) (8981405062675,8981405062685) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw64,![pw177,pw178,pw179,pw180]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw169.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011 : Fin 3 → ℚ := ![(-115695/262144:ℚ), (121313/262144:ℚ), (-16112089/16777216:ℚ)]

private def mixed_011010101011 : ℚ := (-87149/16384:ℚ)

private def form_011010101011 : CornerBilinear := cornerBilinearOf 2 shift_011010101011 mixed_011010101011

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011) (cross:=mixed_011010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011) (ps:=profiles) box_011010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt35 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw141,pw169,pw89] (by decide +kernel) (gx:=gap21Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw181 := cornerPower qLo qHi (32910457/33554432:ℚ) (9697526823653,9697526823658) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (4838279/33554432:ℚ) (464465061655,464465061667) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (404601/33554432:ℚ) (9096955937,9096955940) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (29764729/33554432:ℚ) (8270008139900,8270008139914) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw155,pw42,![pw181,pw182,pw183,pw184]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw76.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010110 : Fin 3 → ℚ := ![(-457431/524288:ℚ), (774817/1048576:ℚ), (-2042419/2097152:ℚ)]

private def mixed_01101010110 : ℚ := (114045/32768:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt32 pt35 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw45,pw169,pw89] (by decide +kernel) (gx:=gap19Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private def box_011010101110 : RayRectangle := box_01101010111.half false false

private def pw185 := cornerPower qLo qHi (2063371/2097152:ℚ) (9745899189345,9745899189350) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (164853/2097152:ℚ) (177564657689,177564657697) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (1013/2097152:ℚ) (55492195,55492198) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1965067/2097152:ℚ) (9020295671415,9020295671424) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw168,pw64,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (33303287/33554432:ℚ) (9881630210503,9881630210507) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (4445449/33554432:ℚ) (406130510484,406130510495) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (273143/33554432:ℚ) (4880260900,4880260904) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (29633271/33554432:ℚ) (8212192104970,8212192104984) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw168,pw42,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw194 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw194.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw194 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101110 : Fin 3 → ℚ := ![(-40949/32768:ℚ), (428839/524288:ℚ), (-16537105/16777216:ℚ)]

private def mixed_011010101110 : ℚ := (98453/16384:ℚ)

private def form_011010101110 : CornerBilinear := cornerBilinearOf 2 shift_011010101110 mixed_011010101110

private theorem check_011010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101110) (cross:=mixed_011010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101110) (ps:=profiles) box_011010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw146,pw169,pw89] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_011010101111 : RayRectangle := box_01101010111.half false true

private theorem check_011010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101111 :=
  adaptiveCornerCheck_omitted (r:=box_011010101111) (main:=2) ![⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9248618931175,9248618931191),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_0110101100 : RayRectangle := box_011010110.half true false

private def pw195 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (31382805/33554432:ℚ) (8993814965825,8993814965834) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (8463083/33554432:ℚ) (1126786631928,1126786631948) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (2022677/33554432:ℚ) (116580449103,116580449110) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (29285653/33554432:ℚ) (8060030285581,8060030285595) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw42,pw195,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (32749489/33554432:ℚ) (9622457333085,9622457333090) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (7096399/33554432:ℚ) (852328468056,852328468073) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1292209/33554432:ℚ) (57306236584,57306236589) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (28555185/33554432:ℚ) (7743721754027,7743721754043) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw64,pw195,![pw200,pw201,pw202,pw203]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw65.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw204 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_0110101100 : Fin 3 → ℚ := ![(-244551/524288:ℚ), (512913/1048576:ℚ), (-61453/65536:ℚ)]

private def mixed_0110101100 : ℚ := (28499/32768:ℚ)

private def form_0110101100 : CornerBilinear := cornerBilinearOf 2 shift_0110101100 mixed_0110101100

private theorem check_0110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101100) (cross:=mixed_0110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101100) (ps:=profiles) box_0110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt42 pt32 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw204,pw76,pw111] (by decide +kernel) (gx:=gap18Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_0110101101 : RayRectangle := box_011010110.half true true

private theorem check_0110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101101 :=
  adaptiveCornerCheck_omitted (r:=box_0110101101) (main:=2) ![⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_split box_011010110 true check_0110101100 check_0110101101

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted (r:=box_011010111) (main:=2) ![⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw205 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (3871479/4194304:ℚ) (8807856989380,8807856989390) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (1895689/4194304:ℚ) (2840258198609,2840258198636) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (725751/4194304:ℚ) (620099005548,620099005563) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (3347191/4194304:ℚ) (6993688906589,6993688906609) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw205,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (30767625/33554432:ℚ) (8715991181604,8715991181615) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (11175415/33554432:ℚ) (1750661688627,1750661688650) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (3504649/33554432:ℚ) (278602359764,278602359774) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (28670473/33554432:ℚ) (7793332997144,7793332997160) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw195,pw15,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (16103301/16777216:ℚ) (9370866830787,9370866830794) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (6965371/16777216:ℚ) (2482560967978,2482560968004) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (2471813/16777216:ℚ) (480595719371,480595719383) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (12957573/16777216:ℚ) (6640077985335,6640077985356) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw195,pw205,![pw214,pw215,pw216,pw217]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw45.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011011000 : Fin 3 → ℚ := ![(-268337/1048576:ℚ), (370159/1048576:ℚ), (-7531597/8388608:ℚ)]

private def mixed_011011000 : ℚ := (27381/131072:ℚ)

private def form_011011000 : CornerBilinear := cornerBilinearOf 2 shift_011011000 mixed_011011000

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011000) (cross:=mixed_011011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011000) (ps:=profiles) box_011011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw31,pw45,pw66] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_011011001 : RayRectangle := box_01101100.half false true

private theorem check_011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011001 :=
  adaptiveCornerCheck_omitted (r:=box_011011001) (main:=2) ![⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_split box_01101100 false check_011011000 check_011011001

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted (r:=box_01101101) (main:=2) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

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

private def box_0111000 : RayRectangle := box_011100.half false false

private def pw218 := cornerPower qLo qHi (30073845/33554432:ℚ) (8406548100121,8406548100134) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (20257803/33554432:ℚ) (4494107994852,4494107994879) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (9102325/33554432:ℚ) (1264631876619,1264631876640) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (25879541/33554432:ℚ) (6625624422470,6625624422492) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw205,pw7,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (16566959/16777216:ℚ) (9802097189227,9802097189231) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (12793169/16777216:ℚ) (6507043759757,6507043759779) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (6081199/16777216:ℚ) (2001973841144,2001973841169) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (10275503/16777216:ℚ) (4597638781153,4597638781180) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw205,pw93,![pw222,pw223,pw224,pw225]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw18.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw226 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_0111000 : Fin 3 → ℚ := ![(-37165/262144:ℚ), (1221933/4194304:ℚ), (-14359899/16777216:ℚ)]

private def mixed_0111000 : ℚ := (14617/262144:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 2 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt22 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw88,pw226,pw88] (by decide +kernel) (gx:=gap29Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted (r:=box_0111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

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

private def pw227 := cornerPower qLo qHi (19248571/33554432:ℚ) (4144451715032,4144451715060) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (22694469/33554432:ℚ) (5380542064424,5380542064450) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (44414395/33554432:ℚ) (15595776406377,15595776406426) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw227,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (836867/1048576:ℚ) (6994606256636,6994606256656) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (312579/1048576:ℚ) (1468520885628,1468520885650) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (473853/1048576:ℚ) (2839600433350,2839600433377) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (1099011/1048576:ℚ) (10772998631431,10772998631439) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw235 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(459767/4194304:ℚ), (188493/2097152:ℚ), (-3449791/4194304:ℚ)]

private def mixed_10000 : ℚ := (103463/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw234,pw30,pw235] (by decide +kernel) (gx:=gap14Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw236 := cornerPower qLo qHi (23202319/33554432:ℚ) (5572623326202,5572623326227) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (27129329/33554432:ℚ) (7139877841243,7139877841262) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (39979535/33554432:ℚ) (13200682456173,13200682456201) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw236,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (15547369/16777216:ℚ) (8863319424649,8863319424659) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (7158761/16777216:ℚ) (2592691529521,2592691529548) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (9618455/16777216:ℚ) (4140472967222,4140472967250) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw239,pw240,pw241,pw239]⟩

private def pw242 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-30121/262144:ℚ), (1218681/8388608:ℚ), (-12857461/16777216:ℚ)]

private def mixed_10001 : ℚ := (-180623/1048576:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw242,pw44,pw55] (by decide +kernel) (gx:=gap15Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw243 := cornerPower qLo qHi (31155845/33554432:ℚ) (8890942303470,8890942303480) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (5990021/33554432:ℚ) (651535989268,651535989283) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (10787195/33554432:ℚ) (1655255053014,1655255053037) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw243,pw244,pw245,pw243]⟩

private def pw246 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(94927/2097152:ℚ), (-24643/1048576:ℚ), (-1843785/2097152:ℚ)]

private def mixed_100100 : ℚ := (-83225/1048576:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 2 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw140,pw31,pw246] (by decide +kernel) (gx:=gap14Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw247 := cornerPower qLo qHi (14499425/16777216:ℚ) (7935281309934,7935281309949) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (1916513/16777216:ℚ) (321096411265,321096411276) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (4374943/16777216:ℚ) (1187906086662,1187906086682) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (16596577/16777216:ℚ) (9829886507977,9829886507981) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower qLo qHi (7872521/8388608:ℚ) (9042592483150,9042592483159) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (532489/8388608:ℚ) (126531534341,126531534348) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (1564663/8388608:ℚ) (698450839097,698450839112) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw251,pw252,pw253,pw251]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(179459/1048576:ℚ), (-50885/262144:ℚ), (-3866467/4194304:ℚ)]

private def mixed_10010100 : ℚ := (6499/131072:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw65,pw204,pw103] (by decide +kernel) (gx:=gap16Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw254 := cornerPower qLo qHi (31387573/33554432:ℚ) (8995980807600,8995980807609) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (69707/33554432:ℚ) (560247714,560247717) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (2166859/33554432:ℚ) (130023731838,130023731845) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (33484725/33554432:ℚ) (9967093518010,9967093518013) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw64,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower qLo qHi (15226635/16777216:ℚ) (8575269641364,8575269641375) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (546571/16777216:ℚ) (43958672276,43958672280) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (2599157/16777216:ℚ) (520425860583,520425860596) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (16275211/16777216:ℚ) (9529918017342,9529918017348) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw64,pw42,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (15964941/16777216:ℚ) (9243575057364,9243575057372) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (236301/16777216:ℚ) (11636739101,11636739105) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (1860851/16777216:ℚ) (306441559159,306441559169) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw64,pw64,![pw262,pw263,pw264,pw262]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(84797/131072:ℚ), (-600145/1048576:ℚ), (-8129539/8388608:ℚ)]

private def mixed_1001010100 : ℚ := (172109/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw76,pw146,pw156] (by decide +kernel) (gx:=gap20Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw265 := cornerPower qLo qHi (7881203/8388608:ℚ) (9058403432391,9058403432400) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (16883/8388608:ℚ) (532795149,532795152) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (769549/8388608:ℚ) (226816640047,226816640055) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (8143347/8388608:ℚ) (9540577263619,9540577263625) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw155,pw64,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (16616243/16777216:ℚ) (9848354321010,9848354321014) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (160973/16777216:ℚ) (6332835430,6332835433) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (685261/16777216:ℚ) (62907558650,62907558655) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (16091955/16777216:ℚ) (9360404291282,9360404291289) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw155,pw3,![pw269,pw270,pw271,pw272]⟩

private def gap30Cap : ℚ := 4*(pw155.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw155 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010 : Fin 3 → ℚ := ![(-45225/262144:ℚ), (-181599/1048576:ℚ), (-3960133/4194304:ℚ)]

private def mixed_10010101010 : ℚ := (-477499/32768:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt15 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw141,pw80] (by decide +kernel) (gx:=gap22Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw273 := cornerPower qLo qHi (2026347/2097152:ℚ) (9470187001828,9470187001835) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (5269/2097152:ℚ) (757274412,757274415) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (136341/2097152:ℚ) (131414736629,131414736636) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw155,pw155,![pw273,pw274,pw275,pw273]⟩

private def pw276 := cornerPower qLo qHi (32650163/33554432:ℚ) (9576242879500,9576242879505) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (144307/33554432:ℚ) (1775193456,1775193459) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (3001421/33554432:ℚ) (217915890400,217915890408) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (31601587/33554432:ℚ) (9093393687243,9093393687251) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw64,pw155,![pw276,pw277,pw278,pw279]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(59017/65536:ℚ), (-548911/524288:ℚ), (-4122231/4194304:ℚ)]

private def mixed_100101010110 : ℚ := (176459/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt58 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw65,pw80] (by decide +kernel) (gx:=gap23Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def box_1001010101110 : RayRectangle := box_100101010111.half true false

private def pw280 := cornerPower qLo qHi (8197119/8388608:ℚ) (9640619657989,9640619657994) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (60417/8388608:ℚ) (4019472989,4019472992) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (453633/8388608:ℚ) (98146738877,98146738883) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (8066047/8388608:ℚ) (9397437210945,9397437210952) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw155,pw168,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (33059051/33554432:ℚ) (9767016474189,9767016474193) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (28907/33554432:ℚ) (138832497,138832500) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (2592533/33554432:ℚ) (172775089513,172775089521) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (31486187/33554432:ℚ) (9040818894841,9040818894850) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw64,pw168,![pw284,pw285,pw286,pw287]⟩

private def shift_1001010101110 : Fin 3 → ℚ := ![(211749/524288:ℚ), (-1963/8192:ℚ), (-16065645/16777216:ℚ)]

private def mixed_1001010101110 : ℚ := (-10491/2048:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt62 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw141,pw89] (by decide +kernel) (gx:=gap23Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half true true

private def box_10010101011110 : RayRectangle := box_1001010101111.half true false

private def pw288 := cornerPower qLo qHi (2064269/2097152:ℚ) (9752622686035,9752622686040) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (16499/2097152:ℚ) (4623446439,4623446442) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (98419/2097152:ℚ) (78396476986,78396476992) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (2015117/2097152:ℚ) (9387137236132,9387137236139) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw155,pw193,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (8323141/8388608:ℚ) (9876587826776,9876587826780) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (69/8388608:ℚ) (87239,87242) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (589755/8388608:ℚ) (148767916741,148767916748) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (7864389/8388608:ℚ) (9027792396958,9027792396967) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw64,pw193,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw297 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw297.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011110 : Fin 3 → ℚ := ![(266343/524288:ℚ), (-115071/131072:ℚ), (-16232971/16777216:ℚ)]

private def mixed_10010101011110 : ℚ := (6315/4096:ℚ)

private def form_10010101011110 : CornerBilinear := cornerBilinearOf 2 shift_10010101011110 mixed_10010101011110

private theorem check_10010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011110) (cross:=mixed_10010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011110) (ps:=profiles) box_10010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw141,pw89] (by decide +kernel) (gx:=gap23Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_10010101011111 : RayRectangle := box_1001010101111.half true true

private def box_100101010111110 : RayRectangle := box_10010101011111.half false false

private def pw298 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (33219999/33554432:ℚ) (9842489831628,9842489831632) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (72289/33554432:ℚ) (593493386,593493389) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1907297/33554432:ℚ) (106217522415,106217522422) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (31909279/33554432:ℚ) (9234123352873,9234123352881) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw298,pw193,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (8352419/8388608:ℚ) (9931710015463,9931710015467) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (36189/8388608:ℚ) (1783955764,1783955767) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (429405/8388608:ℚ) (89969283497,89969283503) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (7959203/8388608:ℚ) (9200907202744,9200907202753) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw298,pw3,![pw303,pw304,pw305,pw306]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw169.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := 4*(pw296.cert.values.hi)

private theorem gap33 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_uniform pw296 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010111110 : Fin 3 → ℚ := ![(42477/131072:ℚ), (-12765/16384:ℚ), (-8050445/8388608:ℚ)]

private def mixed_100101010111110 : ℚ := (14505/2048:ℚ)

private def form_100101010111110 : CornerBilinear := cornerBilinearOf 2 shift_100101010111110 mixed_100101010111110

private theorem check_100101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111110) (cross:=mixed_100101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111110) (ps:=profiles) box_100101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt60 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw76,pw89] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_100101010111111 : RayRectangle := box_10010101011111.half false true

private def box_1001010101111110 : RayRectangle := box_100101010111111.half true false

private def pw307 := cornerPower qLo qHi (8329243/8388608:ℚ) (9888066824736,9888066824739) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (26597/8388608:ℚ) (1094976928,1094976931) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (452581/8388608:ℚ) (97786233956,97786233962) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (7968795/8388608:ℚ) (9218488149530,9218488149538) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw298,pw296,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (33416171/33554432:ℚ) (9934770390185,9934770390189) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (7189/33554432:ℚ) (15298312,15298315) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (2235413/33554432:ℚ) (136603744666,136603744673) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (31450091/33554432:ℚ) (9024397119707,9024397119716) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw64,pw296,![pw311,pw312,pw313,pw314]⟩

private def pw315 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw315.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw315 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw316 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw317 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw317.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw317 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101111110 : Fin 3 → ℚ := ![(136311/262144:ℚ), (48465/65536:ℚ), (-8129615/8388608:ℚ)]

private def mixed_1001010101111110 : ℚ := (-13317/512:ℚ)

private def form_1001010101111110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101111110 mixed_1001010101111110

private theorem check_1001010101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101111110) (cross:=mixed_1001010101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101111110) (ps:=profiles) box_1001010101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw141,pw89] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1001010101111111 : RayRectangle := box_100101010111111.half true true

private def box_10010101011111110 : RayRectangle := box_1001010101111111.half false false

private def pw318 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (8344237/8388608:ℚ) (9916294226417,9916294226421) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (11603/8388608:ℚ) (294037441,294037444) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (503123/8388608:ℚ) (115651399971,115651399978) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (7918253/8388608:ℚ) (9125990358348,9125990358357) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw318,pw296,![pw319,pw320,pw321,pw322]⟩

private def pw323 := cornerPower qLo qHi (16739129/16777216:ℚ) (9964042680233,9964042680236) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (38087/16777216:ℚ) (644836013,644836016) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (955591/16777216:ℚ) (106560642738,106560642744) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (15821625/16777216:ℚ) (9112402457997,9112402458006) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw318,pw3,![pw323,pw324,pw325,pw326]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw315.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw315 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := 4*(pw316.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw316 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011111110 : Fin 3 → ℚ := ![(31245/65536:ℚ), (6117/16384:ℚ), (-2027621/2097152:ℚ)]

private def mixed_10010101011111110 : ℚ := (-4303/256:ℚ)

private def form_10010101011111110 : CornerBilinear := cornerBilinearOf 2 shift_10010101011111110 mixed_10010101011111110

private theorem check_10010101011111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011111110) (cross:=mixed_10010101011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011111110) (ps:=profiles) box_10010101011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt68 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw76,pw89] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_10010101011111111 : RayRectangle := box_1001010101111111.half false true

private theorem check_10010101011111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111111 :=
  adaptiveCornerCheck_omitted (r:=box_10010101011111111) (main:=2) ![⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(508052633,508052636),
    (390184423104,390184423130),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9117258399952,9117258399961),
    (9629511313651,9629511313660),
    (9699741024425,9699741024433)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001010101111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111111 :=
  adaptiveCornerCheck_split box_1001010101111111 false check_10010101011111110 check_10010101011111111

private theorem check_100101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111111 :=
  adaptiveCornerCheck_split box_100101010111111 true check_1001010101111110 check_1001010101111111

private theorem check_10010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111 :=
  adaptiveCornerCheck_split box_10010101011111 false check_100101010111110 check_100101010111111

private theorem check_1001010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_split box_1001010101111 true check_10010101011110 check_10010101011111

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

private def pw327 := cornerPower qLo qHi (32673485/33554432:ℚ) (9587086774288,9587086774294) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (1216205/33554432:ℚ) (52056648271,52056648276) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (5075251/33554432:ℚ) (501034186978,501034186991) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (30576333/33554432:ℚ) (8630258291359,8630258291370) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw42,pw64,![pw327,pw328,pw329,pw330]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(74773/131072:ℚ), (-721247/1048576:ℚ), (-8089443/8388608:ℚ)]

private def mixed_1001010110 : ℚ := (293211/65536:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt58 pt55 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw141,pw45,pw80] (by decide +kernel) (gx:=gap24Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def pw331 := cornerPower qLo qHi (33301845/33554432:ℚ) (9880952069117,9880952069121) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (795989/33554432:ℚ) (26587962162,26587962167) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (4446891/33554432:ℚ) (406339332092,406339332104) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (30156117/33554432:ℚ) (8443027443621,8443027443634) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw42,pw155,![pw331,pw332,pw333,pw334]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(488815/1048576:ℚ), (-143957/262144:ℚ), (-16033467/16777216:ℚ)]

private def mixed_10010101110 : ℚ := (91921/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt62 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw76,pw146,pw89] (by decide +kernel) (gx:=gap24Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def box_1001010111100 : RayRectangle := box_100101011110.half false false

private def pw335 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (32949545/33554432:ℚ) (9715788487024,9715788487029) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (443689/33554432:ℚ) (10528743594,10528743597) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (3750615/33554432:ℚ) (310223396549,310223396560) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (30852393/33554432:ℚ) (8754082273677,8754082273688) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw335,pw155,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (16651297/16777216:ℚ) (9881304305460,9881304305464) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (136225/16777216:ℚ) (4860650670,4860650674) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (1698783/16777216:ℚ) (265231341877,265231341886) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (15340577/16777216:ℚ) (8677198035393,8677198035404) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw335,pw168,![pw340,pw341,pw342,pw343]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw76.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111100 : Fin 3 → ℚ := ![(42073/65536:ℚ), (-129211/131072:ℚ), (-16315315/16777216:ℚ)]

private def mixed_1001010111100 : ℚ := (55839/8192:ℚ)

private def form_1001010111100 : CornerBilinear := cornerBilinearOf 2 shift_1001010111100 mixed_1001010111100

private theorem check_1001010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111100) (cross:=mixed_1001010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111100) (ps:=profiles) box_1001010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw65,pw89] (by decide +kernel) (gx:=gap38Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1001010111101 : RayRectangle := box_100101011110.half false true

private theorem check_1001010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111101 :=
  adaptiveCornerCheck_omitted (r:=box_1001010111101) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9344872755736,9344872755750),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_split box_100101011110 false check_1001010111100 check_1001010111101

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_omitted (r:=box_100101011111) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9248618931175,9248618931191),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_100101100 : RayRectangle := box_10010110.half false false

private def pw344 := cornerPower qLo qHi (30218911/33554432:ℚ) (8470909465555,8470909465567) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (5053087/33554432:ℚ) (497570636208,497570636221) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (9626977/33554432:ℚ) (1382096292383,1382096292404) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (32316063/33554432:ℚ) (9421396279545,9421396279551) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw195,pw15,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (32363267/33554432:ℚ) (9443217552588,9443217552595) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (3003139/33554432:ℚ) (218113622341,218113622350) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (7482621/33554432:ℚ) (927013483955,927013483973) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (30266115/33554432:ℚ) (8491891488335,8491891488347) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw195,pw42,![pw348,pw349,pw350,pw351]⟩

private def shift_100101100 : Fin 3 → ℚ := ![(522271/1048576:ℚ), (-543919/1048576:ℚ), (-4037873/4194304:ℚ)]

private def mixed_100101100 : ℚ := (173439/65536:ℚ)

private def form_100101100 : CornerBilinear := cornerBilinearOf 2 shift_100101100 mixed_100101100

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101100) (cross:=mixed_100101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101100) (ps:=profiles) box_100101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw146,pw140,pw80] (by decide +kernel) (gx:=gap26Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100101101 : RayRectangle := box_10010110.half false true

private def pw352 := cornerPower qLo qHi (1039391/1048576:ℚ) (9861521357545,9861521357549) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (121887/1048576:ℚ) (330085650978,330085650989) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (271329/1048576:ℚ) (1173444768009,1173444768029) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (908319/1048576:ℚ) (7964515063304,7964515063320) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw352,pw353,pw354,pw355]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101101 : Fin 3 → ℚ := ![(47755/262144:ℚ), (-166271/2097152:ℚ), (-15157739/16777216:ℚ)]

private def mixed_100101101 : ℚ := (39689/131072:ℚ)

private def form_100101101 : CornerBilinear := cornerBilinearOf 2 shift_100101101 mixed_100101101

private theorem check_100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101) (cross:=mixed_100101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101) (ps:=profiles) box_100101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt78 pt53 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw45,pw54,pw89] (by decide +kernel) (gx:=gap39Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_split box_10010110 false check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def box_10010111000 : RayRectangle := box_1001011100.half true false

private def pw356 := cornerPower qLo qHi (32071907/33554432:ℚ) (9308826592846,9308826592853) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (1663203/33554432:ℚ) (85493596598,85493596603) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (5676829/33554432:ℚ) (598374490331,598374490345) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (31023331/33554432:ℚ) (8831080734540,8831080734551) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw42,pw335,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (32923063/33554432:ℚ) (9703414880853,9703414880858) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (2514359/33554432:ℚ) (164590918720,164590918727) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (6922825/33554432:ℚ) (819523178848,819523178865) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (29777335/33554432:ℚ) (8275560199110,8275560199124) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw195,pw335,![pw360,pw361,pw362,pw363]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw141.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111000 : Fin 3 → ℚ := ![(263501/1048576:ℚ), (-101589/524288:ℚ), (-7735005/8388608:ℚ)]

private def mixed_10010111000 : ℚ := (22027/32768:ℚ)

private def form_10010111000 : CornerBilinear := cornerBilinearOf 2 shift_10010111000 mixed_10010111000

private theorem check_10010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111000) (cross:=mixed_10010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111000) (ps:=profiles) box_10010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt80 pt78 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw141,pw43,pw89] (by decide +kernel) (gx:=gap26Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_10010111001 : RayRectangle := box_1001011100.half true true

private def box_100101110010 : RayRectangle := box_10010111001.half false false

private def pw364 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (16246317/16777216:ℚ) (9503116241286,9503116241292) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (1041965/16777216:ℚ) (122225390747,122225390754) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (3152339/16777216:ℚ) (706609322595,706609322610) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (15197741/16777216:ℚ) (8549492821356,8549492821368) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw364,pw335,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (4134755/4194304:ℚ) (9775909828059,9775909828064) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (202595/4194304:ℚ) (82061589940,82061589945) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (714909/4194304:ℚ) (605480732451,605480732465) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (3741539/4194304:ℚ) (8343928995502,8343928995515) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw364,pw64,![pw369,pw370,pw371,pw372]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw65.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw76.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110010 : Fin 3 → ℚ := ![(152077/524288:ℚ), (-70989/262144:ℚ), (-15610581/16777216:ℚ)]

private def mixed_100101110010 : ℚ := (4043/4096:ℚ)

private def form_100101110010 : CornerBilinear := cornerBilinearOf 2 shift_100101110010 mixed_100101110010

private theorem check_100101110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110010) (cross:=mixed_100101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110010) (ps:=profiles) box_100101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt73 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw76,pw67,pw111] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_100101110011 : RayRectangle := box_10010111001.half false true

private theorem check_100101110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110011 :=
  adaptiveCornerCheck_omitted (r:=box_100101110011) (main:=2) ![⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111001 :=
  adaptiveCornerCheck_split box_10010111001 false check_100101110010 check_100101110011

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_split box_1001011100 true check_10010111000 check_10010111001

private def box_1001011101 : RayRectangle := box_100101110.half false true

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_omitted (r:=box_1001011101) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_omitted (r:=box_100101111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw373 := cornerPower qLo qHi (14568705/16777216:ℚ) (7995460248790,7995460248805) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (6180097/16777216:ℚ) (2053821834212,2053821834237) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (8499967/16777216:ℚ) (3403739882203,3403739882230) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (16665857/16777216:ℚ) (9895002319768,9895002319772) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw205,pw7,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (33051371/33554432:ℚ) (9763420453030,9763420453034) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (7885547/33554432:ℚ) (1007368688456,1007368688475) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (13085973/33554432:ℚ) (2248222544351,2248222544376) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (28857067/33554432:ℚ) (7873876443644,7873876443659) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw205,pw15,![pw377,pw378,pw379,pw380]⟩

private def shift_1001100 : Fin 3 → ℚ := ![(331883/1048576:ℚ), (-1106077/4194304:ℚ), (-7943979/8388608:ℚ)]

private def mixed_1001100 : ℚ := (115535/131072:ℚ)

private def form_1001100 : CornerBilinear := cornerBilinearOf 2 shift_1001100 mixed_1001100

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100) (cross:=mixed_1001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100) (ps:=profiles) box_1001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt53 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw18,pw128,pw103] (by decide +kernel) (gx:=gap28Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw381 := cornerPower qLo qHi (31068591/33554432:ℚ) (8851509598057,8851509598067) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (10097071/33554432:ℚ) (1490581424432,1490581424454) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (15068753/33554432:ℚ) (2811590079485,2811590079512) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw205,pw205,![pw381,pw382,pw383,pw381]⟩

private def pw384 := cornerPower qLo qHi (8252253/8388608:ℚ) (9743595400350,9743595400355) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (3009373/8388608:ℚ) (1969485080569,1969485080594) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (4330659/8388608:ℚ) (3506713998093,3506713998121) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (7203677/8388608:ℚ) (7855565338160,7855565338176) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw7,pw205,![pw384,pw385,pw386,pw387]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw18.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010 : Fin 3 → ℚ := ![(51863/524288:ℚ), (57625/1048576:ℚ), (-7207909/8388608:ℚ)]

private def mixed_10011010 : ℚ := (16907/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt86 pt52 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw226,pw234,pw80] (by decide +kernel) (gx:=gap43Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half true false

private def box_1001101100 : RayRectangle := box_100110110.half false false

private def pw388 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (32052805/33554432:ℚ) (9300040570146,9300040570154) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (8984133/33554432:ℚ) (1238704214299,1238704214320) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (14084539/33554432:ℚ) (2526141295723,2526141295749) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (29955653/33554432:ℚ) (8354243961864,8354243961877) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw205,pw388,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (8009423/8388608:ℚ) (9293091469916,9293091469924) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (2766543/8388608:ℚ) (1723615503155,1723615503178) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (4049201/8388608:ℚ) (3152417766997,3152417767024) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (7485135/8388608:ℚ) (8347564615846,8347564615860) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw393,pw205,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower qLo qHi (4126985/4194304:ℚ) (9746808782831,9746808782835) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (1243401/4194304:ℚ) (1455668969198,1455668969220) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (1902327/4194304:ℚ) (2856037628804,2856037628831) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (3602697/4194304:ℚ) (7858533193812,7858533193828) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw393,pw388,![pw398,pw399,pw400,pw401]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw18.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw140.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101100 : Fin 3 → ℚ := ![(115631/1048576:ℚ), (14103/524288:ℚ), (-14598989/16777216:ℚ)]

private def mixed_1001101100 : ℚ := (3013/32768:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt88 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw54,pw16,pw111] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half false true

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_omitted (r:=box_1001101101) (main:=2) ![⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 false check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half true true

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_omitted (r:=box_100110111) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw402 := cornerPower qLo qHi (32194999/33554432:ℚ) (9365516527803,9365516527810) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (4932023/33554432:ℚ) (478809127950,478809127963) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (9748041/33554432:ℚ) (1409744951124,1409744951145) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (30097847/33554432:ℚ) (8417184545701,8417184545714) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw15,pw195,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (32100565/33554432:ℚ) (9322013668548,9322013668555) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (6934741/33554432:ℚ) (821760075436,821760075453) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (11939627/33554432:ℚ) (1944167163129,1944167163153) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (30003413/33554432:ℚ) (8375364943554,8375364943567) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw388,pw15,![pw406,pw407,pw408,pw409]⟩

private def pw410 := cornerPower qLo qHi (33126397/33554432:ℚ) (9798570948502,9798570948506) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (5863421/33554432:ℚ) (629845875915,629845875929) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (10913795/33554432:ℚ) (1686150529270,1686150529293) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (28932093/33554432:ℚ) (7906347558307,7906347558323) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw388,pw195,![pw410,pw411,pw412,pw413]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw43.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110000 : Fin 3 → ℚ := ![(19643/131072:ℚ), (-21933/524288:ℚ), (-14969517/16777216:ℚ)]

private def mixed_1001110000 : ℚ := (6661/32768:ℚ)

private def form_1001110000 : CornerBilinear := cornerBilinearOf 2 shift_1001110000 mixed_1001110000

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110000) (cross:=mixed_1001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110000) (ps:=profiles) box_1001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt91 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw67,pw18,pw111] (by decide +kernel) (gx:=gap46Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_1001110001 : RayRectangle := box_100111000.half false true

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_omitted (r:=box_1001110001) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_omitted (r:=box_100111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw414 := cornerPower qLo qHi (13540963/16777216:ℚ) (7120114767508,7120114767528) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (9346659/16777216:ℚ) (3956570271508,3956570271536) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (11624861/16777216:ℚ) (5590678949082,5590678949107) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (17735267/16777216:ℚ) (10920081112787,10920081112797) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw7,pw93,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (13866269/16777216:ℚ) (7393125317821,7393125317839) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (15493859/16777216:ℚ) (8815018457322,8815018457333) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (18060573/16777216:ℚ) (11239247409612,11239247409624) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw93,pw0,![pw418,pw418,pw419,pw420]⟩

private def pw421 := cornerPower qLo qHi (31326919/33554432:ℚ) (8968443363668,8968443363677) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (22938311/33554432:ℚ) (5472458708482,5472458708507) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (27393337/33554432:ℚ) (7250316345813,7250316345832) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw93,pw93,![pw421,pw422,pw423,pw421]⟩

private def pw424 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_101000 : Fin 3 → ℚ := ![(804989/4194304:ℚ), (-255755/4194304:ℚ), (-15164901/16777216:ℚ)]

private def mixed_101000 : ℚ := (142613/524288:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt94 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw88,pw111,pw424] (by decide +kernel) (gx:=gap11Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def pw425 := cornerPower qLo qHi (14674841/16777216:ℚ) (8087978561201,8087978561216) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (10480537/16777216:ℚ) (4743889137535,4743889137562) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (12588135/16777216:ℚ) (6342528820128,6342528820151) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (16771993/16777216:ℚ) (9995066222343,9995066222346) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw112,pw93,![pw425,pw426,pw427,pw428]⟩

private def pw429 := cornerPower qLo qHi (33056213/33554432:ℚ) (9765687575063,9765687575068) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (16278997/33554432:ℚ) (3177810645279,3177810645307) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (21469739/33554432:ℚ) (4927641636431,4927641636458) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (28861909/33554432:ℚ) (7875970563317,7875970563333) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw112,pw7,![pw429,pw430,pw431,pw432]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw433 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_1010010 : Fin 3 → ℚ := ![(748239/2097152:ℚ), (-65227/262144:ℚ), (-8473747/8388608:ℚ)]

private def mixed_1010010 : ℚ := (306281/524288:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt52 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw120,pw433,pw103] (by decide +kernel) (gx:=gap47Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def pw434 := cornerPower qLo qHi (15594115/16777216:ℚ) (8905594513843,8905594513853) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (9302659/16777216:ℚ) (3927089735087,3927089735115) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (11668861/16777216:ℚ) (5624254930538,5624254930563) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw112,pw112,![pw434,pw435,pw436,pw434]⟩

private def pw437 := cornerPower qLo qHi (1036265/1048576:ℚ) (9814554599867,9814554599871) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (643049/1048576:ℚ) (4607060836283,4607060836310) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (798743/1048576:ℚ) (6496340317933,6496340317954) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (905193/1048576:ℚ) (7921114904041,7921114904056) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw93,pw112,![pw437,pw438,pw439,pw440]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw120.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110 : Fin 3 → ℚ := ![(149837/2097152:ℚ), (233669/2097152:ℚ), (-13867179/16777216:ℚ)]

private def mixed_10100110 : ℚ := (4987/262144:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt99 pt96 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw30,pw88,pw80] (by decide +kernel) (gx:=gap48Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def pw441 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (8029589/8388608:ℚ) (9330203723177,9330203723185) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (4359573/8388608:ℚ) (3543894906759,3543894906787) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (5601899/8388608:ℚ) (5273142329046,5273142329072) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (7505301/8388608:ℚ) (8383237716719,8383237716732) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw112,pw441,![pw442,pw443,pw444,pw445]⟩

private def pw446 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (16087091/16777216:ℚ) (9355920349577,9355920349584) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (9795635/16777216:ℚ) (4262009270178,4262009270206) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (12224461/16777216:ℚ) (6054568901638,6054568901662) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (15038515/16777216:ℚ) (8407959241820,8407959241833) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw446,pw112,![pw447,pw448,pw449,pw450]⟩

private def pw451 := cornerPower qLo qHi (33102505/33554432:ℚ) (9787372228035,9787372228039) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (18422441/33554432:ℚ) (3866085532331,3866085532358) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (23520599/33554432:ℚ) (5694267782613,5694267782637) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (28908201/33554432:ℚ) (7896001792882,7896001792898) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw446,pw441,![pw451,pw452,pw453,pw454]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw120.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw32.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011100 : Fin 3 → ℚ := ![(40327/524288:ℚ), (25105/262144:ℚ), (-7016527/8388608:ℚ)]

private def mixed_1010011100 : ℚ := (1803/65536:ℚ)

private def form_1010011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011100 mixed_1010011100

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100) (cross:=mixed_1010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100) (ps:=profiles) box_1010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt101 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw234,pw101,pw111] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_1010011101 : RayRectangle := box_101001110.half true true

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_omitted (r:=box_1010011101) (main:=2) ![⟨(5129342821721,5129342821747),
    (7596218781107,7596218781148),
    (8031758343689,8031758343724)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 true check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half false true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted (r:=box_101001111) (main:=2) ![⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw455 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (14856717/16777216:ℚ) (8247430475276,8247430475289) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (16600563/16777216:ℚ) (9833628619872,9833628619876) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (16953869/16777216:ℚ) (10167399281901,10167399281906) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw455,pw0,![pw456,pw456,pw457,pw458]⟩

private def pw459 := cornerPower qLo qHi (33304663/33554432:ℚ) (9882277329533,9882277329537) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (24916055/33554432:ℚ) (6238941731293,6238941731315) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (29609897/33554432:ℚ) (8201927758018,8201927758032) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (29110359/33554432:ℚ) (7983698365094,7983698365109) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw455,pw93,![pw459,pw460,pw461,pw462]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw101.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw463 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_1010100 : Fin 3 → ℚ := ![(4027/65536:ℚ), (581011/4194304:ℚ), (-6761559/8388608:ℚ)]

private def mixed_1010100 : ℚ := (197/32768:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt96 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw66,pw80,pw463] (by decide +kernel) (gx:=gap51Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def pw464 := cornerPower qLo qHi (15749123/16777216:ℚ) (9046307558641,9046307558650) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (13651971/16777216:ℚ) (7212851036229,7212851036248) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (15708157/16777216:ℚ) (9009040349192,9009040349201) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw455,pw455,![pw464,pw465,pw466,pw464]⟩

private def pw467 := cornerPower qLo qHi (15847165/16777216:ℚ) (9135727726004,9135727726012) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (17707267/16777216:ℚ) (10892768419664,10892768419673) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw467,pw467,pw468,pw467]⟩

private def pw469 := cornerPower qLo qHi (33478479/33554432:ℚ) (9964146932338,9964146932341) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (29284175/33554432:ℚ) (8059385569094,8059385569108) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (33630385/33554432:ℚ) (10035900572428,10035900572431) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw0,pw455,![pw469,pw470,pw471,pw470]⟩

private def pw472 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap52Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw472.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw472 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap53Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw472.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw472 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010 : Fin 3 → ℚ := ![(15195/262144:ℚ), (307699/2097152:ℚ), (-6692785/8388608:ℚ)]

private def mixed_10101010 : ℚ := (663/262144:ℚ)

private def form_10101010 : CornerBilinear := cornerBilinearOf 2 shift_10101010 mixed_10101010

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010) (cross:=mixed_10101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010) (ps:=profiles) box_10101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt106 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw89,pw103,pw156] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def pw473 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (16199341/16777216:ℚ) (9459601284540,9459601284546) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (13053613/16777216:ℚ) (6718251593624,6718251593645) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (15257939/16777216:ℚ) (8603228772062,8603228772074) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (15150765/16777216:ℚ) (8507645914113,8507645914125) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw455,pw473,![pw474,pw475,pw476,pw477]⟩

private def pw478 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (1015261/1048576:ℚ) (9501131380566,9501131380573) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (884189/1048576:ℚ) (7631781186535,7631781186551) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (1016355/1048576:ℚ) (9517363333165,9517363333171) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (949725/1048576:ℚ) (8547583939383,8547583939395) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw478,pw455,![pw479,pw480,pw481,pw482]⟩

private def pw483 := cornerPower qLo qHi (33388347/33554432:ℚ) (9921662466178,9921662466181) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (27096891/33554432:ℚ) (7126351732973,7126351732992) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (31623365/33554432:ℚ) (9103328086397,9103328086406) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (29194043/33554432:ℚ) (8020105192750,8020105192765) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw478,pw473,![pw483,pw484,pw485,pw486]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw472.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw472 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap55Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw44.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100 : Fin 3 → ℚ := ![(16161/262144:ℚ), (70983/524288:ℚ), (-6776043/8388608:ℚ)]

private def mixed_1010101100 : ℚ := (441/65536:ℚ)

private def form_1010101100 : CornerBilinear := cornerBilinearOf 2 shift_1010101100 mixed_1010101100

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100) (cross:=mixed_1010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100) (ps:=profiles) box_1010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt109 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw88,pw80,pw89] (by decide +kernel) (gx:=gap54Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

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

private def box_1010110 : RayRectangle := box_101011.half true false

private def box_10101100 : RayRectangle := box_1010110.half false false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def pw487 := cornerPower qLo qHi (32240493/33554432:ℚ) (9386500893907,9386500893914) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (21754733/33554432:ℚ) (5031716740961,5031716740988) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (26479763/33554432:ℚ) (6870828630515,6870828630535) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (30143341/33554432:ℚ) (8437358751702,8437358751715) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw93,pw446,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (16157867/16777216:ℚ) (9421244256151,9421244256158) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (11963563/16777216:ℚ) (5851044881047,5851044881071) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (14250837/16777216:ℚ) (7720734417269,7720734417286) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (15109291/16777216:ℚ) (8470763293370,8470763293383) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw473,pw93,![pw491,pw492,pw493,pw494]⟩

private def pw495 := cornerPower qLo qHi (16614167/16777216:ℚ) (9846404201171,9846404201175) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (11371287/16777216:ℚ) (5398629804213,5398629804238) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (13794537/16777216:ℚ) (7332599272007,7332599272025) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (14517015/16777216:ℚ) (7950544679628,7950544679643) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw473,pw446,![pw495,pw496,pw497,pw498]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw101.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap57Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw30.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000 : Fin 3 → ℚ := ![(71449/1048576:ℚ), (61657/524288:ℚ), (-13787067/16777216:ℚ)]

private def mixed_1010110000 : ℚ := (487/32768:ℚ)

private def form_1010110000 : CornerBilinear := cornerBilinearOf 2 shift_1010110000 mixed_1010110000

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000) (cross:=mixed_1010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000) (ps:=profiles) box_1010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt112 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw242,pw472,pw111] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_1010110001 : RayRectangle := box_101011000.half true true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted (r:=box_1010110001) (main:=2) ![⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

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

private def box_10101101 : RayRectangle := box_1010110.half false true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101101) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 false check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half true true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_101100000 : RayRectangle := box_10110000.half false false

private def box_1011000000 : RayRectangle := box_101100000.half true false

private def pw499 := cornerPower qLo qHi (8011725/8388608:ℚ) (9297325167150,9297325167158) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (3293133/8388608:ℚ) (2271838370040,2271838370066) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (4571187/8388608:ℚ) (3820386845923,3820386845951) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (7487437/8388608:ℚ) (8351633951601,8351633951614) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw7,pw393,![pw499,pw500,pw501,pw502]⟩

private def pw503 := cornerPower qLo qHi (16037515/16777216:ℚ) (9310263317355,9310263317363) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (7648907/16777216:ℚ) (2879630566755,2879630566782) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (10176885/16777216:ℚ) (4527898369398,4527898369425) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (14988939/16777216:ℚ) (8364070110873,8364070110886) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw441,pw7,![pw503,pw504,pw505,pw506]⟩

private def pw507 := cornerPower qLo qHi (16511987/16777216:ℚ) (9750596285070,9750596285075) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (7074803/16777216:ℚ) (2544662994666,2544662994693) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (9702413/16777216:ℚ) (4197902030381,4197902030408) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (14414835/16777216:ℚ) (7862031369586,7862031369601) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw441,pw393,![pw507,pw508,pw509,pw510]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap59Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw226.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw226 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000000 : Fin 3 → ℚ := ![(23507/262144:ℚ), (35335/524288:ℚ), (-7149217/8388608:ℚ)]

private def mixed_1011000000 : ℚ := (1609/32768:ℚ)

private def form_1011000000 : CornerBilinear := cornerBilinearOf 2 shift_1011000000 mixed_1011000000

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000000) (cross:=mixed_1011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000000) (ps:=profiles) box_1011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw31,pw120,pw111] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_1011000001 : RayRectangle := box_101100000.half true true

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_omitted (r:=box_1011000001) (main:=2) ![⟨(3669518874201,3669518874229),
    (6666666666663,6666666666715),
    (7142184228789,7142184228836)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted (r:=box_101100001) (main:=2) ![⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def pw511 := cornerPower qLo qHi (32845865/33554432:ℚ) (9667377653838,9667377653843) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (1232855/33554432:ℚ) (53190705238,53190705243) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (708567/33554432:ℚ) (22110726291,22110726295) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (32321577/33554432:ℚ) (9423944307867,9423944307874) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw3,pw168,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower qLo qHi (32878789/33554432:ℚ) (9682741036731,9682741036736) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (675643/33554432:ℚ) (20504628875,20504628879) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (1199931/33554432:ℚ) (50956942456,50956942461) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (32354501/33554432:ℚ) (9439163833142,9439163833149) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw168,pw3,![pw515,pw516,pw517,pw518]⟩

private def pw519 := cornerPower qLo qHi (16632677/16777216:ℚ) (9863796859730,9863796859734) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (406683/16777216:ℚ) (27513784609,27513784613) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (16108389/16777216:ℚ) (9375560052597,9375560052604) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw168,pw168,![pw519,pw520,pw520,pw521]⟩

private def gap60Cap : ℚ := 4*(pw193.cert.values.hi)

private theorem gap60 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_uniform pw193 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000000 : Fin 3 → ℚ := ![(1103/262144:ℚ), (34027/262144:ℚ), (-3960133/4194304:ℚ)]

private def mixed_11000000000000 : ℚ := (-9903/256:ℚ)

private def form_11000000000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000 mixed_11000000000000

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000) (cross:=mixed_11000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000) (ps:=profiles) box_11000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt118 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw76,pw76,pw80] (by decide +kernel) (gx:=gap60Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def box_110000000000010 : RayRectangle := box_11000000000001.half false false

private def pw522 := cornerPower qLo qHi (33081161/33554432:ℚ) (9777371810525,9777371810529) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (997559/33554432:ℚ) (38024310105,38024310109) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (735415/33554432:ℚ) (23453228133,23453228137) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (32294729/33554432:ℚ) (9411540199195,9411540199202) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw193,pw168,![pw522,pw523,pw524,pw525]⟩

private def pw526 := cornerPower qLo qHi (16667617/16777216:ℚ) (9896658598109,9896658598112) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (633887/16777216:ℚ) (55598245909,55598245914) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (240671/16777216:ℚ) (11979667127,11979667131) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (16012257/16777216:ℚ) (9287033665738,9287033665745) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw193,pw155,![pw526,pw527,pw528,pw529]⟩

private def gap61Cap : ℚ := 4*(pw296.cert.values.hi)

private theorem gap61 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_uniform pw296 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap62Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw194.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw194 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000010 : Fin 3 → ℚ := ![(-175253/131072:ℚ), (-31479/131072:ℚ), (-15743547/16777216:ℚ)]

private def mixed_110000000000010 : ℚ := (71029/2048:ℚ)

private def form_110000000000010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000010 mixed_110000000000010

private theorem check_110000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000010) (cross:=mixed_110000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000010) (ps:=profiles) box_110000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt37 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw76,pw169,pw89] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_110000000000011 : RayRectangle := box_11000000000001.half false true

private def pw530 := cornerPower qLo qHi (33490929/33554432:ℚ) (9970020608243,9970020608246) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (1112079/33554432:ℚ) (45171747863,45171747868) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (587791/33554432:ℚ) (16442605519,16442605523) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (31918065/33554432:ℚ) (9238153527301,9238153527309) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw168,pw155,![pw530,pw531,pw532,pw533]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw297.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000011 : Fin 3 → ℚ := ![(-81619/131072:ℚ), (-20427/262144:ℚ), (-15837181/16777216:ℚ)]

private def mixed_110000000000011 : ℚ := (14249/1024:ℚ)

private def form_110000000000011 : CornerBilinear := cornerBilinearOf 2 shift_110000000000011 mixed_110000000000011

private theorem check_110000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011) (cross:=mixed_110000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011) (ps:=profiles) box_110000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt122 pt120 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw76,pw169,pw89] (by decide +kernel) (gx:=gap63Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_split box_11000000000001 false check_110000000000010 check_110000000000011

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def box_110000000000100 : RayRectangle := box_11000000000010.half true false

private def pw534 := cornerPower qLo qHi (2066463/2097152:ℚ) (9769056777947,9769056777952) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (47073/2097152:ℚ) (24356890883,24356890887) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (63457/2097152:ℚ) (39102419147,39102419151) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (2017311/2097152:ℚ) (9403341405398,9403341405405) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw168,pw193,![pw534,pw535,pw536,pw537]⟩

private def pw538 := cornerPower qLo qHi (16691653/16777216:ℚ) (9919288327737,9919288327740) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (216635/16777216:ℚ) (10139573061,10139573065) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (609851/16777216:ℚ) (52294085588,52294085593) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (16036293/16777216:ℚ) (9309138957303,9309138957311) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw155,pw193,![pw538,pw539,pw540,pw541]⟩

private def shift_110000000000100 : Fin 3 → ℚ := ![(-91553/262144:ℚ), (-43673/65536:ℚ), (-3936969/4194304:ℚ)]

private def mixed_110000000000100 : ℚ := (33799/2048:ℚ)

private def form_110000000000100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000100 mixed_110000000000100

private theorem check_110000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000100) (cross:=mixed_110000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000100) (ps:=profiles) box_110000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt124 pt60 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw76,pw89] (by decide +kernel) (gx:=gap62Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_110000000000101 : RayRectangle := box_11000000000010.half true true

private def box_1100000000001010 : RayRectangle := box_110000000000101.half false false

private def pw542 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (8316951/8388608:ℚ) (9864948313222,9864948313226) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (137193/8388608:ℚ) (14746523272,14746523276) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (268265/8388608:ℚ) (42685614482,42685614487) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (8054807/8388608:ℚ) (9376690134319,9376690134326) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw542,pw193,![pw543,pw544,pw545,pw546]⟩

private def pw547 := cornerPower qLo qHi (16699489/16777216:ℚ) (9926669990652,9926669990656) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (339871/16777216:ℚ) (20702144218,20702144222) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (470943/16777216:ℚ) (34716184113,34716184117) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (16044129/16777216:ℚ) (9316349716778,9316349716786) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw542,pw168,![pw547,pw548,pw549,pw550]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw194.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw194 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001010 : Fin 3 → ℚ := ![(-4503/4096:ℚ), (-106209/65536:ℚ), (-7766955/8388608:ℚ)]

private def mixed_1100000000001010 : ℚ := (17693/256:ℚ)

private def form_1100000000001010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001010 mixed_1100000000001010

private theorem check_1100000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001010) (cross:=mixed_1100000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001010) (ps:=profiles) box_1100000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt120 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw76,pw89] (by decide +kernel) (gx:=gap64Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_1100000000001011 : RayRectangle := box_110000000000101.half false true

private def pw551 := cornerPower qLo qHi (16761915/16777216:ℚ) (9985548829189,9985548829192) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (277445/16777216:ℚ) (15007942669,15007942672) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (539589/16777216:ℚ) (43071989501,43071989505) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (15975483/16777216:ℚ) (9253251116587,9253251116595) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw155,pw168,![pw551,pw552,pw553,pw554]⟩

private def pw555 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw555.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw555 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001011 : Fin 3 → ℚ := ![(3115/16384:ℚ), (6987/32768:ℚ), (-8020479/8388608:ℚ)]

private def mixed_1100000000001011 : ℚ := (-4675/512:ℚ)

private def form_1100000000001011 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001011 mixed_1100000000001011

private theorem check_1100000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001011) (cross:=mixed_1100000000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001011) (ps:=profiles) box_1100000000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt127 pt125 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw76,pw89] (by decide +kernel) (gx:=gap65Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_110000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101 :=
  adaptiveCornerCheck_split box_110000000000101 false check_1100000000001010 check_1100000000001011

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_split box_11000000000010 true check_110000000000100 check_110000000000101

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def box_110000000000110 : RayRectangle := box_11000000000011.half false false

private def box_1100000000001100 : RayRectangle := box_110000000000110.half true false

private def pw556 := cornerPower qLo qHi (33382291/33554432:ℚ) (9918810322843,9918810322847) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (958573/33554432:ℚ) (35696057693,35696057697) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (696429/33554432:ℚ) (21513413825,21513413829) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (32071571/33554432:ℚ) (9308672022174,9308672022181) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw168,pw542,![pw556,pw557,pw558,pw559]⟩

private def pw560 := cornerPower qLo qHi (33521241/33554432:ℚ) (9984326580607,9984326580610) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (819623/33554432:ℚ) (27850005339,27850005343) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (31948377/33554432:ℚ) (9252062748162,9252062748170) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw542,pw542,![pw560,pw561,pw561,pw562]⟩

private def shift_1100000000001100 : Fin 3 → ℚ := ![(2025/32768:ℚ), (24787/131072:ℚ), (-125065/131072:ℚ)]

private def mixed_1100000000001100 : ℚ := (-2663/512:ℚ)

private def form_1100000000001100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001100 mixed_1100000000001100

private theorem check_1100000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001100) (cross:=mixed_1100000000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001100) (ps:=profiles) box_1100000000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt129 pt127 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw169,pw89] (by decide +kernel) (gx:=gap64Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_1100000000001101 : RayRectangle := box_110000000000110.half true true

private def box_11000000000011010 : RayRectangle := box_1100000000001101.half false false

private def box_110000000000110100 : RayRectangle := box_11000000000011010.half true false

private def pw563 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (33437637/33554432:ℚ) (9944887415780,9944887415783) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (1034299/33554432:ℚ) (40267731413,40267731418) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (641083/33554432:ℚ) (18867309769,18867309773) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (31995845/33554432:ℚ) (9273859829338,9273859829346) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw168,pw563,![pw564,pw565,pw566,pw567]⟩

private def pw568 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (8363205/8388608:ℚ) (9952045528706,9952045528709) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (222011/8388608:ℚ) (31623812594,31623812598) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (189243/8388608:ℚ) (24552158453,24552158457) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (8002757/8388608:ℚ) (9280835786337,9280835786345) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw568,pw542,![pw569,pw570,pw571,pw572]⟩

private def pw573 := cornerPower qLo qHi (33510251/33554432:ℚ) (9979138894085,9979138894088) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (961685/33554432:ℚ) (35879908542,35879908547) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (699541/33554432:ℚ) (21665979891,21665979894) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (31937387/33554432:ℚ) (9247018891296,9247018891304) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw568,pw563,![pw573,pw574,pw575,pw576]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw194.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw194 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap67Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw555.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw555 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000110100 : Fin 3 → ℚ := ![(7517/65536:ℚ), (9265/32768:ℚ), (-16040923/16777216:ℚ)]

private def mixed_110000000000110100 : ℚ := (-2085/256:ℚ)

private def form_110000000000110100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110100 mixed_110000000000110100

private theorem check_110000000000110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110100) (cross:=mixed_110000000000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110100) (ps:=profiles) box_110000000000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt131 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw169,pw89] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_110000000000110101 : RayRectangle := box_11000000000011010.half true true

private theorem check_110000000000110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110101 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000110101) (main:=2) ![⟨(16532833861,16532833865),
    (877914951986,877914952028),
    (1000325106974,1000325107019)⟩,⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9699741024425,9699741024433),
    (9746361034200,9746361034208)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011010 :=
  adaptiveCornerCheck_split box_11000000000011010 true check_110000000000110100 check_110000000000110101

private def box_11000000000011011 : RayRectangle := box_1100000000001101.half false true

private theorem check_11000000000011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011011) (main:=2) ![⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9676371313717,9676371313726),
    (9746361034200,9746361034208)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001101 :=
  adaptiveCornerCheck_split box_1100000000001101 false check_11000000000011010 check_11000000000011011

private theorem check_110000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110 :=
  adaptiveCornerCheck_split box_110000000000110 true check_1100000000001100 check_1100000000001101

private def box_110000000000111 : RayRectangle := box_11000000000011.half false true

private def box_1100000000001110 : RayRectangle := box_110000000000111.half true false

private def box_11000000000011100 : RayRectangle := box_1100000000001110.half false false

private def box_110000000000111000 : RayRectangle := box_11000000000011100.half true false

private def pw577 := cornerPower qLo qHi (33461191/33554432:ℚ) (9955992897804,9955992897808) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (748601/33554432:ℚ) (24123217939,24123217943) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (879673/33554432:ℚ) (31152644915,31152644919) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (32019399/33554432:ℚ) (9284682740531,9284682740538) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw542,pw568,![pw577,pw578,pw579,pw580]⟩

private def pw581 := cornerPower qLo qHi (16731261/16777216:ℚ) (9956620587910,9956620587913) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (308099/16777216:ℚ) (17719773749,17719773753) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (504707/16777216:ℚ) (38743010302,38743010306) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (16010365/16777216:ℚ) (9285294465516,9285294465524) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw563,pw168,![pw581,pw582,pw583,pw584]⟩

private def pw585 := cornerPower qLo qHi (16763469/16777216:ℚ) (9987016166928,9987016166932) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (341427/16777216:ℚ) (20852565951,20852565955) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (472499/16777216:ℚ) (34898159022,34898159027) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (15977037/16777216:ℚ) (9254677783905,9254677783913) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw563,pw568,![pw585,pw586,pw587,pw588]⟩

private def shift_110000000000111000 : Fin 3 → ℚ := ![(2701/16384:ℚ), (16541/65536:ℚ), (-8022259/8388608:ℚ)]

private def mixed_110000000000111000 : ℚ := (-2203/256:ℚ)

private def form_110000000000111000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111000 mixed_110000000000111000

private theorem check_110000000000111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111000) (cross:=mixed_110000000000111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111000) (ps:=profiles) box_110000000000111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw169,pw89] (by decide +kernel) (gx:=gap67Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_110000000000111001 : RayRectangle := box_11000000000011100.half true true

private theorem check_110000000000111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000000111001) (main:=2) ![⟨(29611959643,29611959648),
    (1112907909340,1112907909388),
    (1217925126736,1217925126785)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9699741024425,9699741024433),
    (9746361034200,9746361034208)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011100 :=
  adaptiveCornerCheck_split box_11000000000011100 true check_110000000000111000 check_110000000000111001

private def box_11000000000011101 : RayRectangle := box_1100000000001110.half false true

private theorem check_11000000000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000011101) (main:=2) ![⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9676371313717,9676371313726),
    (9746361034200,9746361034208)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110 :=
  adaptiveCornerCheck_split box_1100000000001110 false check_11000000000011100 check_11000000000011101

private def box_1100000000001111 : RayRectangle := box_110000000000111.half true true

private theorem check_1100000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000001111) (main:=2) ![⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9629511313651,9629511313660),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111 :=
  adaptiveCornerCheck_split box_110000000000111 true check_1100000000001110 check_1100000000001111

private theorem check_11000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_split box_11000000000011 false check_110000000000110 check_110000000000111

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def box_11000000000100 : RayRectangle := box_1100000000010.half false false

private def box_110000000001000 : RayRectangle := box_11000000000100.half true false

private def box_1100000000010000 : RayRectangle := box_110000000001000.half false false

private def pw589 := cornerPower qLo qHi (16664813/16777216:ℚ) (9894019893916,9894019893920) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (898835/16777216:ℚ) (96705102303,96705102309) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (112403/16777216:ℚ) (3584127590,3584127593) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (15878381/16777216:ℚ) (9164266668952,9164266668960) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw3,pw298,![pw589,pw590,pw591,pw592]⟩

private def pw593 := cornerPower qLo qHi (16627093/16777216:ℚ) (9858548740197,9858548740201) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (674411/16777216:ℚ) (61336200367,61336200372) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (215659/16777216:ℚ) (10067264978,10067264982) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (16037269/16777216:ℚ) (9310036969159,9310036969166) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw296,pw155,![pw593,pw594,pw595,pw596]⟩

private def pw597 := cornerPower qLo qHi (4177701/4194304:ℚ) (9937332514161,9937332514164) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (213211/4194304:ℚ) (88980695680,88980695686) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (32987/4194304:ℚ) (4621003866,4621003869) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (3964709/4194304:ℚ) (9146393985808,9146393985816) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw296,pw298,![pw597,pw598,pw599,pw600]⟩

private def gap68Cap : ℚ := 4*(pw316.cert.values.hi)

private theorem gap68 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_uniform pw316 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000010000 : Fin 3 → ℚ := ![(-157/65536:ℚ), (103485/262144:ℚ), (-16076433/16777216:ℚ)]

private def mixed_1100000000010000 : ℚ := (-8763/1024:ℚ)

private def form_1100000000010000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000010000 mixed_1100000000010000

private theorem check_1100000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010000) (cross:=mixed_1100000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010000) (ps:=profiles) box_1100000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt137 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw76,pw169,pw89] (by decide +kernel) (gx:=gap68Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1100000000010001 : RayRectangle := box_110000000001000.half false true

private def pw601 := cornerPower qLo qHi (2094453/2097152:ℚ) (9979609473922,9979609473925) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (101003/2097152:ℚ) (81683777813,81683777818) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (19083/2097152:ℚ) (5822614939,5822614943) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (1979765/2097152:ℚ) (9127464557317,9127464557326) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw193,pw298,![pw601,pw602,pw603,pw604]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw317.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw317 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000010001 : Fin 3 → ℚ := ![(209/8192:ℚ), (51657/131072:ℚ), (-8039131/8388608:ℚ)]

private def mixed_1100000000010001 : ℚ := (-537/64:ℚ)

private def form_1100000000010001 : CornerBilinear := cornerBilinearOf 2 shift_1100000000010001 mixed_1100000000010001

private theorem check_1100000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010001) (cross:=mixed_1100000000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010001) (ps:=profiles) box_1100000000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt139 pt122 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw76,pw169,pw89] (by decide +kernel) (gx:=gap69Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_110000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000 :=
  adaptiveCornerCheck_split box_110000000001000 false check_1100000000010000 check_1100000000010001

private def box_110000000001001 : RayRectangle := box_11000000000100.half true true

private theorem check_110000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000001001) (main:=2) ![⟨(1524157901,1524157904),
    (0,0),
    (585276634656,585276634690)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9087358276476,9087358276484),
    (9582488958570,9582488958580),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100 :=
  adaptiveCornerCheck_split box_11000000000100 true check_110000000001000 check_110000000001001

private def box_11000000000101 : RayRectangle := box_1100000000010.half false true

private def box_110000000001010 : RayRectangle := box_11000000000101.half true false

private def box_1100000000010100 : RayRectangle := box_110000000001010.half true false

private def box_11000000000101000 : RayRectangle := box_1100000000010100.half false false

private def pw605 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (4178421/4194304:ℚ) (9940047114171,9940047114175) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (179723/4194304:ℚ) (67870672497,67870672503) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (48651/4194304:ℚ) (8554548468,8554548471) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (3981813/4194304:ℚ) (9209012474425,9209012474434) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw193,pw605,![pw606,pw607,pw608,pw609]⟩

private def pw610 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (33414141/33554432:ℚ) (9933813838453,9933813838457) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (1188867/33554432:ℚ) (50214258671,50214258676) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (533507/33554432:ℚ) (14101683458,14101683462) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (31972349/33554432:ℚ) (9263068211186,9263068211193) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw610,pw155,![pw611,pw612,pw613,pw614]⟩

private def pw615 := cornerPower qLo qHi (523601/524288:ℚ) (9979239428507,9979239428511) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (21167/524288:ℚ) (61759526439,61759526444) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (6831/524288:ℚ) (10285134186,10285134189) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (496977/524288:ℚ) (9187039247020,9187039247028) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw610,pw605,![pw615,pw616,pw617,pw618]⟩

private def gap70Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw297.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap71Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw169.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000101000 : Fin 3 → ℚ := ![(3385/65536:ℚ), (11829/32768:ℚ), (-4016295/4194304:ℚ)]

private def mixed_11000000000101000 : ℚ := (-4189/512:ℚ)

private def form_11000000000101000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000101000 mixed_11000000000101000

private theorem check_11000000000101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000101000) (cross:=mixed_11000000000101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000101000) (ps:=profiles) box_11000000000101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw76,pw169,pw89] (by decide +kernel) (gx:=gap70Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_11000000000101001 : RayRectangle := box_1100000000010100.half false true

private theorem check_11000000000101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000000101001) (main:=2) ![⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(49598501587,49598501592),
    (1316872427980,1316872428031),
    (1500487660462,1500487660517)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9676371313717,9676371313726),
    (9746361034200,9746361034208)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010100 :=
  adaptiveCornerCheck_split box_1100000000010100 false check_11000000000101000 check_11000000000101001

private def box_1100000000010101 : RayRectangle := box_110000000001010.half true true

private theorem check_1100000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000010101) (main:=2) ![⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9629511313651,9629511313660),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001010 :=
  adaptiveCornerCheck_split box_110000000001010 true check_1100000000010100 check_1100000000010101

private def box_110000000001011 : RayRectangle := box_11000000000101.half true true

private theorem check_110000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000001011) (main:=2) ![⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8968120748267,8968120748277),
    (9535302314482,9535302314493),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101 :=
  adaptiveCornerCheck_split box_11000000000101 true check_110000000001010 check_110000000001011

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_split box_1100000000010 false check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000011) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9440428223900,9440428223913),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def box_11000000001000 : RayRectangle := box_1100000000100.half true false

private def box_110000000010000 : RayRectangle := box_11000000001000.half false false

private def box_1100000000100000 : RayRectangle := box_110000000010000.half true false

private def pw619 := cornerPower qLo qHi (33309247/33554432:ℚ) (9884433251695,9884433251699) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (376257/33554432:ℚ) (8107792547,8107792550) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (1293761/33554432:ℚ) (57415363615,57415363620) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (32129599/33554432:ℚ) (9335380786548,9335380786556) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw155,pw296,![pw619,pw620,pw621,pw622]⟩

private def pw623 := cornerPower qLo qHi (16749283/16777216:ℚ) (9973624233375,9973624233378) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (93469/16777216:ℚ) (2675541121,2675541125) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (814365/16777216:ℚ) (82702094589,82702094595) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (15897315/16777216:ℚ) (9181592907108,9181592907116) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw298,pw296,![pw623,pw624,pw625,pw626]⟩

private def shift_1100000000100000 : Fin 3 → ℚ := ![(42477/131072:ℚ), (13033/65536:ℚ), (-8050445/8388608:ℚ)]

private def mixed_1100000000100000 : ℚ := (-12129/1024:ℚ)

private def form_1100000000100000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100000 mixed_1100000000100000

private theorem check_1100000000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100000) (cross:=mixed_1100000000100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100000) (ps:=profiles) box_1100000000100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt144 pt68 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw76,pw89] (by decide +kernel) (gx:=gap32Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_1100000000100001 : RayRectangle := box_110000000010000.half true true

private def box_11000000001000010 : RayRectangle := box_1100000000100001.half false false

private def pw627 := cornerPower qLo qHi (16704773/16777216:ℚ) (9931648764402,9931648764406) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (137979/16777216:ℚ) (4960217741,4960217744) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (727803/16777216:ℚ) (69208909149,69208909154) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (15983877/16777216:ℚ) (9260958288371,9260958288379) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw605,pw296,![pw627,pw628,pw629,pw630]⟩

private def pw631 := cornerPower qLo qHi (33488979/33554432:ℚ) (9969100550535,9969100550538) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (327597/33554432:ℚ) (6509918890,6509918893) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (1376173/33554432:ℚ) (63319167072,63319167077) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (31916115/33554432:ℚ) (9237258998222,9237258998230) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw605,pw193,![pw631,pw632,pw633,pw634]⟩

private def shift_11000000001000010 : Fin 3 → ℚ := ![(36147/131072:ℚ), (12973/65536:ℚ), (-251223/262144:ℚ)]

private def mixed_11000000001000010 : ℚ := (-2687/256:ℚ)

private def form_11000000001000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000010 mixed_11000000001000010

private theorem check_11000000001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000010) (cross:=mixed_11000000001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000010) (ps:=profiles) box_11000000001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt125 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw76,pw89] (by decide +kernel) (gx:=gap71Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_11000000001000011 : RayRectangle := box_1100000000100001.half false true

private def box_110000000010000110 : RayRectangle := box_11000000001000011.half false false

private def pw635 := cornerPower qLo qHi (11/256:ℚ) (68170788409,68170788415) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (16727773/16777216:ℚ) (9953330918401,9953330918405) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (114979/16777216:ℚ) (3715185325,3715185328) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (770339/16777216:ℚ) (75728600139,75728600145) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (15941341/16777216:ℚ) (9221927156062,9221927156070) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw635,pw296,![pw636,pw637,pw638,pw639]⟩

private def pw640 := cornerPower qLo qHi (16768941/16777216:ℚ) (9992183642081,9992183642084) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (139347/16777216:ℚ) (5038389282,5038389286) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (729171/16777216:ℚ) (69415205658,69415205663) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (15916973/16777216:ℚ) (9199594444301,9199594444309) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw635,pw193,![pw640,pw641,pw642,pw643]⟩

private def pw644 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap72Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (11/256:ℚ) pw644.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((11/256:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw644 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010000110 : Fin 3 → ℚ := ![(22439/65536:ℚ), (15133/65536:ℚ), (-16121927/16777216:ℚ)]

private def mixed_110000000010000110 : ℚ := (-2903/256:ℚ)

private def form_110000000010000110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010000110 mixed_110000000010000110

private theorem check_110000000010000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010000110) (cross:=mixed_110000000010000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010000110) (ps:=profiles) box_110000000010000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt147 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw76,pw89] (by decide +kernel) (gx:=gap72Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_110000000010000111 : RayRectangle := box_11000000001000011.half false true

private theorem check_110000000010000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000111 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010000111) (main:=2) ![⟨(73146957020,73146957025),
    (1586520166651,1586520166707),
    (1669361864012,1669361864069)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9207176050528,9207176050536),
    (9676371313717,9676371313726),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000011 :=
  adaptiveCornerCheck_split box_11000000001000011 false check_110000000010000110 check_110000000010000111

private theorem check_1100000000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100001 :=
  adaptiveCornerCheck_split box_1100000000100001 false check_11000000001000010 check_11000000001000011

private theorem check_110000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000 :=
  adaptiveCornerCheck_split box_110000000010000 true check_1100000000100000 check_1100000000100001

private def box_110000000010001 : RayRectangle := box_11000000001000.half false true

private theorem check_110000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010001) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(1524157901,1524157904),
    (0,0),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9087358276476,9087358276484),
    (9582488958570,9582488958580),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_split box_11000000001000 false check_110000000010000 check_110000000010001

private def box_11000000001001 : RayRectangle := box_1100000000100.half true true

private def box_110000000010010 : RayRectangle := box_11000000001001.half false false

private def box_1100000000100100 : RayRectangle := box_110000000010010.half false false

private def box_11000000001001000 : RayRectangle := box_1100000000100100.half true false

private def box_110000000010010000 : RayRectangle := box_11000000001001000.half false false

private def pw645 := cornerPower qLo qHi (8363699/8388608:ℚ) (9952977265090,9952977265094) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (123213/8388608:ℚ) (12436862950,12436862953) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (287053/8388608:ℚ) (47519994808,47519994813) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (8003251/8388608:ℚ) (9281743818517,9281743818525) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw155,pw610,![pw645,pw646,pw647,pw648]⟩

private def pw649 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (4179677/4194304:ℚ) (9944783238091,9944783238095) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (47395/4194304:ℚ) (8207164074,8207164078) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (162083/4194304:ℚ) (57619690226,57619690231) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (3999453/4194304:ℚ) (9273758303325,9273758303333) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw649,pw193,![pw650,pw651,pw652,pw653]⟩

private def pw654 := cornerPower qLo qHi (33511411/33554432:ℚ) (9979686410021,9979686410024) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (436237/33554432:ℚ) (10249845186,10249845189) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (1222669/33554432:ℚ) (52495849808,52495849813) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (31938547/33554432:ℚ) (9247551224994,9247551225002) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw649,pw610,![pw654,pw655,pw656,pw657]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw169.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010000 : Fin 3 → ℚ := ![(4109/16384:ℚ), (7043/32768:ℚ), (-8035155/8388608:ℚ)]

private def mixed_110000000010010000 : ℚ := (-2505/256:ℚ)

private def form_110000000010010000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010000 mixed_110000000010010000

private theorem check_110000000010010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010000) (cross:=mixed_110000000010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010000) (ps:=profiles) box_110000000010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt150 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw76,pw89] (by decide +kernel) (gx:=gap73Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_110000000010010001 : RayRectangle := box_11000000001001000.half false true

private def box_1100000000100100010 : RayRectangle := box_110000000010010001.half true false

private def pw658 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (33474741/33554432:ℚ) (9962383663591,9962383663595) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (407371/33554432:ℚ) (9195864944,9195864947) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (1259339/33554432:ℚ) (55013083271,55013083276) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (31967413/33554432:ℚ) (9260801715751,9260801715759) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw649,pw658,![pw659,pw660,pw661,pw662]⟩

private def pw663 := cornerPower qLo qHi (33527625/33554432:ℚ) (9987340521627,9987340521630) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (354487/33554432:ℚ) (7376953095,7376953099) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (1337527/33554432:ℚ) (60524115862,60524115868) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (31889225/33554432:ℚ) (9224926932005,9224926932013) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw605,pw658,![pw663,pw664,pw665,pw666]⟩

private def pw667 := cornerPower (2-qHi) (2-qLo) (256/9:ℚ) (40129474075564,40129474076999) (by decide +kernel)

private def gap74Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (5/128:ℚ) pw667.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw667 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw668 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap75Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw297.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100010 : Fin 3 → ℚ := ![(19257/65536:ℚ), (1833/8192:ℚ), (-16094389/16777216:ℚ)]

private def mixed_1100000000100100010 : ℚ := (-1321/128:ℚ)

private def form_1100000000100100010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100010 mixed_1100000000100100010

private theorem check_1100000000100100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100010) (cross:=mixed_1100000000100100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100010) (ps:=profiles) box_1100000000100100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt153 pt147 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw169,pw76,pw89] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_1100000000100100011 : RayRectangle := box_110000000010010001.half true true

private theorem check_1100000000100100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100100011) (main:=2) ![⟨(54036251293,54036251298),
    (1410801822968,1410801823021),
    (1500487660462,1500487660517)⟩,⟨(7574532044,7574532048),
    (666883404649,666883404685),
    (741938606226,741938606264)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9252256904159,9252256904167),
    (9699741024425,9699741024433),
    (9734720886086,9734720886093)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010001 :=
  adaptiveCornerCheck_split box_110000000010010001 true check_1100000000100100010 check_1100000000100100011

private theorem check_11000000001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000 :=
  adaptiveCornerCheck_split box_11000000001001000 false check_110000000010010000 check_110000000010010001

private def box_11000000001001001 : RayRectangle := box_1100000000100100.half true true

private theorem check_11000000001001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001001) (main:=2) ![⟨(49598501587,49598501592),
    (1316872427980,1316872428031),
    (1500487660462,1500487660517)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9237220924104,9237220924112),
    (9676371313717,9676371313726),
    (9746361034200,9746361034208)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100 :=
  adaptiveCornerCheck_split box_1100000000100100 true check_11000000001001000 check_11000000001001001

private def box_1100000000100101 : RayRectangle := box_110000000010010.half false true

private theorem check_1100000000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100101) (main:=2) ![⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9629511313651,9629511313660),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010 :=
  adaptiveCornerCheck_split box_110000000010010 false check_1100000000100100 check_1100000000100101

private def box_110000000010011 : RayRectangle := box_11000000001001.half false true

private theorem check_110000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010011) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8968120748267,8968120748277),
    (9535302314482,9535302314493),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_split box_11000000001001 false check_110000000010010 check_110000000010011

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 true check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9440428223900,9440428223913),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000011) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000001) (main:=2) ![⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_omitted (r:=box_110000001) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw669 := cornerPower qLo qHi (19090339/16777216:ℚ) (12271749503875,12271749503894) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (2313123/16777216:ℚ) (432619624530,432619624542) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (6075485/16777216:ℚ) (1998993204574,1998993204598) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (10701731/16777216:ℚ) (4903553582192,4903553582218) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw669,pw670,pw671,pw672]⟩

private def pw673 := cornerPower qLo qHi (1632635/1048576:ℚ) (20173030925024,20173030925122) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (464517/1048576:ℚ) (2751439406690,2751439406717) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (59771/1048576:ℚ) (106692346764,106692346771) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw673,pw674,pw675,pw675]⟩

private def pw676 := cornerPower qLo qHi (45332013/33554432:ℚ) (16109551690562,16109551690617) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (11777581/33554432:ℚ) (1902511938213,1902511938237) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (21776851/33554432:ℚ) (5039827404379,5039827404406) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw676,pw677,pw678,pw677]⟩

private def pw679 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw679,pw680,pw680,pw680]⟩

private def gap76Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap76 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw681 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def shift_111 : Fin 3 → ℚ := ![(1237273/8388608:ℚ), (4054443/8388608:ℚ), (-14252127/16777216:ℚ)]

private def mixed_111 : ℚ := (-337207/524288:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 2 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt156 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw681,pw31,pw17,pw17] (by decide +kernel) (gx:=gap9Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(972356107/2097152000:ℚ), (1692397807/4194304000:ℚ), (557193979/4194304000:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(3888204883/8388608000:ℚ), (1785534403/4194304000:ℚ), (929334311/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3980731979/8388608000:ℚ), (3385984359/8388608000:ℚ), (510945831/4194304000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3980644919/8388608000:ℚ), (347862877/838860800:ℚ), (929334311/8388608000:ℚ)]]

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


end HlawkaExplicitHighZeroBox1001110Ray2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(972356107/2097152000:ℚ), (1692397807/4194304000:ℚ), (557193979/4194304000:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(3888204883/8388608000:ℚ), (1785534403/4194304000:ℚ), (929334311/8388608000:ℚ)], ![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3980731979/8388608000:ℚ), (3385984359/8388608000:ℚ), (510945831/4194304000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3980644919/8388608000:ℚ), (347862877/838860800:ℚ), (929334311/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox1001110Ray2.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

