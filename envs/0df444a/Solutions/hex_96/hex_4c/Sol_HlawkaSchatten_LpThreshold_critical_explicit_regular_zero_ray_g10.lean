-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:20:45.627978+00:00
-- url     : https://prove2.me/submissions/6a3ee611-c4fb-4d24-93a4-d80e210464a1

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

namespace HlawkaExplicitZeroBox101Ray2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)],![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)]⟩,
  ⟨![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)],![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)]⟩,
  ⟨![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)],![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)]⟩,
  ⟨![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)],![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)]⟩,
  ⟨![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)]⟩,
  ⟨![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)]⟩,
  ⟨![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)]⟩,
  ⟨![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (4408589/16777216:ℚ) (1202418408270,1202418408290) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (12368627/16777216:ℚ) (6168129678870,6168129678893) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (21185805/16777216:ℚ) (14474262471788,14474262471827) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (5397111/16777216:ℚ) (1656964391488,1656964391511) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (11380105/16777216:ℚ) (5405266646430,5405266646455) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (22174327/16777216:ℚ) (15559204259801,15559204259850) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (13948467/16777216:ℚ) (7462707877801,7462707877819) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2828749/16777216:ℚ) (595148169099,595148169113) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw10]⟩

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_00 : Fin 3 → ℚ := ![(-575635/4194304:ℚ), (-40687/2097152:ℚ), (-5559859/8388608:ℚ)]

private def mixed_00 : ℚ := (-8259529/16777216:ℚ)

private def form_00 : CornerBilinear := cornerBilinearOf 2 shift_00 mixed_00

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00) (cross:=mixed_00)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00) (ps:=profiles) box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw17 := cornerPower qLo qHi (18219673/33554432:ℚ) (3798859078164,3798859078192) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (1442457/33554432:ℚ) (68220630347,68220630353) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (15334759/33554432:ℚ) (2890660899595,2890660899622) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (34996889/33554432:ℚ) (10689869386436,10689869386444) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw17,pw18,pw19,pw20]⟩

private def pw21 := cornerPower qLo qHi (4107667/8388608:ℚ) (3224865263943,3224865263971) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (8475245/8388608:ℚ) (10164187671015,10164187671019) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (8301971/8388608:ℚ) (9836801283445,9836801283449) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw21,pw21,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (23619647/33554432:ℚ) (5732320745705,5732320745729) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (6842431/33554432:ℚ) (804490356870,804490356887) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (26712001/33554432:ℚ) (6966582992876,6966582992896) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw24,pw25,pw26,pw24]⟩

private def pw27 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw28.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(1612553/4194304:ℚ), (963157/8388608:ℚ), (-2216977/4194304:ℚ)]

private def mixed_0100 : ℚ := (29559/524288:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw32 := cornerPower qLo qHi (12024733/16777216:ℚ) (5898532335417,5898532335441) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (558179/16777216:ℚ) (45447539284,45447539288) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (4752483/16777216:ℚ) (1354436390420,1354436390441) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (16219037/16777216:ℚ) (9477837171813,9477837171820) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw27,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (5163455/8388608:ℚ) (4634148424062,4634148424089) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (969151/8388608:ℚ) (326901641618,326901641628) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (5322305/8388608:ℚ) (4862135244471,4862135244498) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (7260607/8388608:ℚ) (7954189877945,7954189877960) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (12750223/16777216:ℚ) (6472456155269,6472456155291) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (167311/16777216:ℚ) (6732561554,6732561557) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (8221297/16777216:ℚ) (3228576019356,3228576019384) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw27,pw27,![pw40,pw41,pw42,pw40]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap3Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_010100 : Fin 3 → ℚ := ![(3726491/4194304:ℚ), (-1635489/4194304:ℚ), (-13102043/16777216:ℚ)]

private def mixed_010100 : ℚ := (983167/1048576:ℚ)

private def form_010100 : CornerBilinear := cornerBilinearOf 2 shift_010100 mixed_010100

private theorem check_010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010100) (cross:=mixed_010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010100) (ps:=profiles) box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw48] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def pw49 := cornerPower qLo qHi (25024677/33554432:ℚ) (6282105713859,6282105713881) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (141147/33554432:ℚ) (1713977399,1713977402) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (12724059/33554432:ℚ) (2150472569722,2150472569747) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (29218981/33554432:ℚ) (8030966320250,8030966320265) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw43,pw27,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (29724375/33554432:ℚ) (8252244281382,8252244281396) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (3830057/33554432:ℚ) (320702294904,320702294915) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (8024361/33554432:ℚ) (1035619688392,1035619688410) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (25530071/33554432:ℚ) (6484378075481,6484378075503) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap5Cap : ℚ := 4*(pw57.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw57 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap6Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_0101010 : Fin 3 → ℚ := ![(269711/2097152:ℚ), (86709/1048576:ℚ), (-5559859/8388608:ℚ)]

private def mixed_0101010 : ℚ := (-426115/262144:ℚ)

private def form_0101010 : CornerBilinear := cornerBilinearOf 2 shift_0101010 mixed_0101010

private theorem check_0101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010) (cross:=mixed_0101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010) (ps:=profiles) box_0101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt3 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw59,pw60,pw61] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0101011 : RayRectangle := box_010101.half false true

private def pw62 := cornerPower qLo qHi (31291109/33554432:ℚ) (8952199944551,8952199944561) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (2263323/33554432:ℚ) (139316833323,139316833330) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (10651931/33554432:ℚ) (1622478814150,1622478814173) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (22902501/33554432:ℚ) (5458924091194,5458924091219) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw62,pw63,pw64,pw65]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw46.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_0101011 : Fin 3 → ℚ := ![(265209/1048576:ℚ), (585571/4194304:ℚ), (-11380425/16777216:ℚ)]

private def mixed_0101011 : ℚ := (-1090965/524288:ℚ)

private def form_0101011 : CornerBilinear := cornerBilinearOf 2 shift_0101011 mixed_0101011

private theorem check_0101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101011) (cross:=mixed_0101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101011) (ps:=profiles) box_0101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw46,pw28,pw67] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw68 := cornerPower qLo qHi (27762025/33554432:ℚ) (7405588330891,7405588330909) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2596201/33554432:ℚ) (173162690430,173162690438) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (22569623/33554432:ℚ) (5333703911697,5333703911722) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (19373417/33554432:ℚ) (4187137627330,4187137627357) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw27,![pw68,pw69,pw70,pw71]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_010110 : Fin 3 → ℚ := ![(2636973/4194304:ℚ), (-678285/2097152:ℚ), (-12012525/16777216:ℚ)]

private def mixed_010110 : ℚ := (88031/131072:ℚ)

private def form_010110 : CornerBilinear := cornerBilinearOf 2 shift_010110 mixed_010110

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110) (cross:=mixed_010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110) (ps:=profiles) box_010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw72,pw73,pw67] (by decide +kernel) (gx:=gap8Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half true false

private def pw74 := cornerPower qLo qHi (28837011/33554432:ℚ) (7865204600368,7865204600384) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (523117/33554432:ℚ) (13668892882,13668892885) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (13106029/33554432:ℚ) (2253686298960,2253686298985) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (24642707/33554432:ℚ) (6130806146885,6130806146908) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw27,pw43,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (30249325/33554432:ℚ) (8484426193419,8484426193432) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (889197/33554432:ℚ) (31688914380,31688914384) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (20082323/33554432:ℚ) (4432562716604,4432562716631) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (17666413/33554432:ℚ) (3617654185301,3617654185328) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw43,![pw78,pw79,pw80,pw81]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw46.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_0101110 : Fin 3 → ℚ := ![(3631255/4194304:ℚ), (-1044339/1048576:ℚ), (-14833311/16777216:ℚ)]

private def mixed_0101110 : ℚ := (849265/524288:ℚ)

private def form_0101110 : CornerBilinear := cornerBilinearOf 2 shift_0101110 mixed_0101110

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101110) (cross:=mixed_0101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101110) (ps:=profiles) box_0101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt14 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw82,pw15,pw45] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0101111 : RayRectangle := box_010111.half true true

private def box_01011110 : RayRectangle := box_0101111.half true false

private def pw83 := cornerPower qLo qHi (30142857/33554432:ℚ) (8437144029258,8437144029271) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1314423/33554432:ℚ) (58875471255,58875471260) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (11800183/33554432:ℚ) (1908301967840,1908301967864) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (23851401/33554432:ℚ) (5821722529302,5821722529326) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw27,pw57,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (31710839/33554432:ℚ) (9143271132049,9143271132057) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (253559/33554432:ℚ) (4337417684,4337417688) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (18620809/33554432:ℚ) (3932273411808,3932273411836) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (17030775/33554432:ℚ) (3413532231467,3413532231495) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw12,pw57,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw92.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_01011110 : Fin 3 → ℚ := ![(1235327/2097152:ℚ), (-50801/524288:ℚ), (-12947837/16777216:ℚ)]

private def mixed_01011110 : ℚ := (-38917/65536:ℚ)

private def form_01011110 : CornerBilinear := cornerBilinearOf 2 shift_01011110 mixed_01011110

private theorem check_01011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011110) (cross:=mixed_01011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011110) (ps:=profiles) box_01011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw92,pw93,pw14] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_01011111 : RayRectangle := box_0101111.half true true

private def box_010111110 : RayRectangle := box_01011111.half false false

private def pw94 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (15643995/16777216:ℚ) (8950785680434,8950785680443) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (84645/16777216:ℚ) (2286405100,2286405103) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (7424677/16777216:ℚ) (2746984328962,2746984328989) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (10401115/16777216:ℚ) (4687037086424,4687037086451) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw94,pw57,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (32749913/33554432:ℚ) (9622654788004,9622654788010) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (804519/33554432:ℚ) (27040967254,27040967258) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (13387431/33554432:ℚ) (2330861776802,2330861776827) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (20167001/33554432:ℚ) (4462222329682,4462222329709) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw94,pw3,![pw99,pw100,pw101,pw102]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw91.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw91 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_010111110 : Fin 3 → ℚ := ![(159587/524288:ℚ), (263833/524288:ℚ), (-11596285/16777216:ℚ)]

private def mixed_010111110 : ℚ := (-313671/131072:ℚ)

private def form_010111110 : CornerBilinear := cornerBilinearOf 2 shift_010111110 mixed_010111110

private theorem check_010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010111110) (cross:=mixed_010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010111110) (ps:=profiles) box_010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt12 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw82,pw104,pw29] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_010111111 : RayRectangle := box_01011111.half false true

private def box_0101111110 : RayRectangle := box_010111111.half true false

private def pw105 := cornerPower qLo qHi (32054021/33554432:ℚ) (9300599781766,9300599781774) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (451835/33554432:ℚ) (10836765282,10836765286) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (14083323/33554432:ℚ) (2525795629773,2525795629799) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (20519685/33554432:ℚ) (4586537765947,4586537765974) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw94,pw91,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (16276049/16777216:ℚ) (9530695753136,9530695753142) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (23121/16777216:ℚ) (292332244,292332247) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (8889775/16777216:ℚ) (3654442873902,3654442873930) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (8411729/16777216:ℚ) (3347906847298,3347906847326) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw12,pw91,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw113.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw115.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw116 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_0101111110 : Fin 3 → ℚ := ![(1523847/2097152:ℚ), (-16059/524288:ℚ), (-14322921/16777216:ℚ)]

private def mixed_0101111110 : ℚ := (-18807/16384:ℚ)

private def form_0101111110 : CornerBilinear := cornerBilinearOf 2 shift_0101111110 mixed_0101111110

private theorem check_0101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101111110) (cross:=mixed_0101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101111110) (ps:=profiles) box_0101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw115,pw116,pw93] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_0101111111 : RayRectangle := box_010111111.half true true

private def box_01011111110 : RayRectangle := box_0101111111.half false false

private def pw117 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (16203765/16777216:ℚ) (9463696193783,9463696193790) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (49163/16777216:ℚ) (966408585,966408588) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (7913483/16777216:ℚ) (3039092828889,3039092828916) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (9388021/16777216:ℚ) (3984357447923,3984357447951) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw117,pw91,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (16604001/16777216:ℚ) (9836856684004,9836856684008) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (173215/16777216:ℚ) (7112977879,7112977882) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (7513247/16777216:ℚ) (2799103129104,2799103129131) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (9263969/16777216:ℚ) (3901234259750,3901234259778) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw117,pw3,![pw122,pw123,pw124,pw125]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw113.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw114.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw114 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01011111110 : Fin 3 → ℚ := ![(590487/1048576:ℚ), (113969/131072:ℚ), (-13224163/16777216:ℚ)]

private def mixed_01011111110 : ℚ := (-26145/8192:ℚ)

private def form_01011111110 : CornerBilinear := cornerBilinearOf 2 shift_01011111110 mixed_01011111110

private theorem check_01011111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011111110) (cross:=mixed_01011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011111110) (ps:=profiles) box_01011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt19 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw115,pw28,pw93] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_01011111111 : RayRectangle := box_0101111111.half false true

private theorem check_01011111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011111111 :=
  adaptiveCornerCheck_omitted (r:=box_01011111111) (main:=2) ![⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3842044763828,3842044763856),
    (6666666666663,6666666666715),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111111 :=
  adaptiveCornerCheck_split box_0101111111 false check_01011111110 check_01011111111

private theorem check_010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111111 :=
  adaptiveCornerCheck_split box_010111111 true check_0101111110 check_0101111111

private theorem check_01011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011111 :=
  adaptiveCornerCheck_split box_01011111 false check_010111110 check_010111111

private theorem check_0101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_split box_0101111 true check_01011110 check_01011111

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 true check_0101110 check_0101111

private theorem check_01011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def pw126 := cornerPower qLo qHi (11273445/16777216:ℚ) (5325191505039,5325191505065) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (22280987/16777216:ℚ) (15677990916693,15677990916743) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw126,pw126,pw127,pw126]⟩

private def pw128 := cornerPower qLo qHi (29054433/33554432:ℚ) (7959401785318,7959401785333) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (12277217/33554432:ℚ) (2032011625090,2032011625114) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (38054431/33554432:ℚ) (12207498118256,12207498118276) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw128,pw129,pw130,pw129]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw28.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110 : Fin 3 → ℚ := ![(1817629/4194304:ℚ), (518193/8388608:ℚ), (-2319515/4194304:ℚ)]

private def mixed_0110 : ℚ := (170359/1048576:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 2 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw15,pw31,pw103] (by decide +kernel) (gx:=gap17Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def box_011100 : RayRectangle := box_01110.half false false

private def pw131 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (26319249/33554432:ℚ) (6804933151822,6804933151843) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (9542033/33554432:ℚ) (1362817649867,1362817649889) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (32401007/33554432:ℚ) (9460677245595,9460677245602) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (17930641/33554432:ℚ) (3703786929625,3703786929653) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw131,pw12,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (30202707/33554432:ℚ) (8463711258517,8463711258529) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (5036883/33554432:ℚ) (495044065309,495044065322) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (28517549/33554432:ℚ) (7727551392396,7727551392413) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (13425491/33554432:ℚ) (2341373353903,2341373353929) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw131,pw27,![pw136,pw137,pw138,pw139]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw28.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_011100 : Fin 3 → ℚ := ![(1006271/2097152:ℚ), (-232957/2097152:ℚ), (-10763663/16777216:ℚ)]

private def mixed_011100 : ℚ := (32365/131072:ℚ)

private def form_011100 : CornerBilinear := cornerBilinearOf 2 shift_011100 mixed_011100

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100) (cross:=mixed_011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100) (ps:=profiles) box_011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt13 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw140,pw61,pw29] (by decide +kernel) (gx:=gap18Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_011101 : RayRectangle := box_01110.half false true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted (r:=box_011101) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 false check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half true true

private def box_011110 : RayRectangle := box_01111.half true false

private def box_0111100 : RayRectangle := box_011110.half false false

private def pw141 := cornerPower qLo qHi (32389029/33554432:ℚ) (9455134562401,9455134562408) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (3028901/33554432:ℚ) (221086608736,221086608745) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (26331227/33554432:ℚ) (6809842360259,6809842360279) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (11417509/33554432:ℚ) (1811150699422,1811150699446) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw131,pw43,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_0111100 : Fin 3 → ℚ := ![(1177789/2097152:ℚ), (-124013/262144:ℚ), (-12281957/16777216:ℚ)]

private def mixed_0111100 : ℚ := (150489/262144:ℚ)

private def form_0111100 : CornerBilinear := cornerBilinearOf 2 shift_0111100 mixed_0111100

private theorem check_0111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111100) (cross:=mixed_0111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111100) (ps:=profiles) box_0111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw145,pw67,pw146] (by decide +kernel) (gx:=gap18Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0111101 : RayRectangle := box_011110.half false true

private theorem check_0111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111101 :=
  adaptiveCornerCheck_omitted (r:=box_0111101) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011110 :=
  adaptiveCornerCheck_split box_011110 false check_0111100 check_0111101

private def box_011111 : RayRectangle := box_01111.half true true

private def box_0111110 : RayRectangle := box_011111.half false false

private theorem check_0111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111110 :=
  adaptiveCornerCheck_omitted (r:=box_0111110) (main:=2) ![⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0111111 : RayRectangle := box_011111.half false true

private theorem check_0111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111111 :=
  adaptiveCornerCheck_omitted (r:=box_0111111) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (0,0),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011111 :=
  adaptiveCornerCheck_split box_011111 false check_0111110 check_0111111

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_split box_01111 true check_011110 check_011111

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw147 := cornerPower qLo qHi (13457077/33554432:ℚ) (2350110161304,2350110161330) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (36874571/33554432:ℚ) (11613072646940,11613072646954) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (30234293/33554432:ℚ) (8477744609686,8477744609698) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw147,pw148,pw147,pw149]⟩

private def pw150 := cornerPower qLo qHi (17477987/33554432:ℚ) (3556689327954,3556689327981) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16076445/33554432:ℚ) (3115369654430,3115369654457) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (700771/33554432:ℚ) (21726390400,21726390404) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (34255203/33554432:ℚ) (10333029276518,10333029276523) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (338653/524288:ℚ) (5002076831041,5002076831068) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (447779/524288:ℚ) (7787897896830,7787897896847) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (76509/524288:ℚ) (473366345153,473366345166) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw154,pw155,pw156,pw154]⟩

private def pw157 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw158 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(-272201/8388608:ℚ), (4636897/8388608:ℚ), (-2340395/4194304:ℚ)]

private def mixed_1000 : ℚ := (222047/2097152:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 2 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw157,pw60,pw158] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def pw159 := cornerPower qLo qHi (19306283/33554432:ℚ) (4164163875657,4164163875685) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (22636757/33554432:ℚ) (5358871617481,5358871617507) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (2529067/33554432:ℚ) (166119515695,166119515702) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (27694891/33554432:ℚ) (7377224651795,7377224651813) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw12,pw27,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (30996461/33554432:ℚ) (8818960750666,8818960750677) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (10946579/33554432:ℚ) (1694185470842,1694185470865) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (2557971/33554432:ℚ) (169138662788,169138662796) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (22607853/33554432:ℚ) (5348030505403,5348030505428) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw27,![pw163,pw164,pw165,pw166]⟩

private def gap19Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010 : Fin 3 → ℚ := ![(-2030339/8388608:ℚ), (1094777/4194304:ℚ), (-5559859/8388608:ℚ)]

private def mixed_10010 : ℚ := (-1271231/2097152:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 2 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt3 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw15,pw59,pw30] (by decide +kernel) (gx:=gap19Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw167 := cornerPower qLo qHi (3145827/4194304:ℚ) (6338674492441,6338674492463) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (2097053/4194304:ℚ) (3333083932999,3333083933027) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (99/4194304:ℚ) (463808,463811) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw27,pw27,![pw167,pw168,pw169,pw167]⟩

private def pw170 := cornerPower qLo qHi (13280865/16777216:ℚ) (6904568694592,6904568694612) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (11884959/16777216:ℚ) (5790231326985,5790231327009) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (697953/16777216:ℚ) (64764235016,64764235021) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (9086561/16777216:ℚ) (3783486884988,3783486885016) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw170,pw171,pw172,pw173]⟩

private def shift_100110 : Fin 3 → ℚ := ![(-329803/524288:ℚ), (3771585/4194304:ℚ), (-6913507/8388608:ℚ)]

private def mixed_100110 : ℚ := (972395/1048576:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 2 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt31 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw67,pw145,pw13] (by decide +kernel) (gx:=gap4Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw174 := cornerPower qLo qHi (14209085/16777216:ℚ) (7684913058571,7684913058588) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (6762435/16777216:ℚ) (2368902477803,2368902477829) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (470979/16777216:ℚ) (34720390360,34720390365) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (12111933/16777216:ℚ) (5966471975048,5966471975072) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw43,pw27,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (14782847/16777216:ℚ) (8182529618722,8182529618736) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (10382977/16777216:ℚ) (4674089009777,4674089009804) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (102783/16777216:ℚ) (3110263524,3110263527) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (8491391/16777216:ℚ) (3398298431593,3398298431621) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw43,pw12,![pw178,pw179,pw180,pw181]⟩

private def shift_1001110 : Fin 3 → ℚ := ![(-175249/262144:ℚ), (1647185/2097152:ℚ), (-6996287/8388608:ℚ)]

private def mixed_1001110 : ℚ := (123795/262144:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 2 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw29,pw92,pw45] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half false false

private def pw182 := cornerPower qLo qHi (29736277/33554432:ℚ) (8257482084103,8257482084117) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (12206763/33554432:ℚ) (2013560588263,2013560588287) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (1721003/33554432:ℚ) (90250304128,90250304134) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (23444821/33554432:ℚ) (5665218057678,5665218057702) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw57,pw27,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (15715345/16777216:ℚ) (9015575242123,9015575242132) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (9450479/16777216:ℚ) (4026452862138,4026452862165) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (13295/16777216:ℚ) (121613354,121613357) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (8375313/16777216:ℚ) (3324963924745,3324963924772) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw57,pw12,![pw186,pw187,pw188,pw189]⟩

private def shift_10011110 : Fin 3 → ℚ := ![(138679/524288:ℚ), (976501/2097152:ℚ), (-6017933/8388608:ℚ)]

private def mixed_10011110 : ℚ := (-546889/262144:ℚ)

private def form_10011110 : CornerBilinear := cornerBilinearOf 2 shift_10011110 mixed_10011110

private theorem check_10011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011110) (cross:=mixed_10011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011110) (ps:=profiles) box_10011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw93,pw92,pw14] (by decide +kernel) (gx:=gap10Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_10011111 : RayRectangle := box_1001111.half false true

private def box_100111110 : RayRectangle := box_10011111.half true false

private def pw190 := cornerPower qLo qHi (30886653/33554432:ℚ) (8769494633060,8769494633070) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (15250691/33554432:ℚ) (2865584080468,2865584080495) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (570627/33554432:ℚ) (15688130577,15688130580) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (20400893/33554432:ℚ) (4544524746261,4544524746288) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw57,pw94,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (8074911/8388608:ℚ) (9413810539200,9413810539207) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (3459425/8388608:ℚ) (2456332452401,2456332452427) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (313697/8388608:ℚ) (54698315940,54698315945) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (4929183/8388608:ℚ) (4305349875377,4305349875404) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw94,![pw194,pw195,pw196,pw197]⟩

private def shift_100111110 : Fin 3 → ℚ := ![(47003/524288:ℚ), (793969/2097152:ℚ), (-11612879/16777216:ℚ)]

private def mixed_100111110 : ℚ := (-152807/131072:ℚ)

private def form_100111110 : CornerBilinear := cornerBilinearOf 2 shift_100111110 mixed_100111110

private theorem check_100111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111110) (cross:=mixed_100111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111110) (ps:=profiles) box_100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt40 pt33 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw104,pw82,pw29] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_100111111 : RayRectangle := box_10011111.half true true

private def pw198 := cornerPower qLo qHi (33137471/33554432:ℚ) (9803763185519,9803763185524) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (17194177/33554432:ℚ) (3465587101354,3465587101382) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (416961/33554432:ℚ) (9541335076,9541335080) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (16360255/33554432:ℚ) (3202988495174,3202988495201) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw198,pw199,pw200,pw201]⟩

private def shift_100111111 : Fin 3 → ℚ := ![(516955/1048576:ℚ), (1259325/2097152:ℚ), (-13008947/16777216:ℚ)]

private def mixed_100111111 : ℚ := (-146895/65536:ℚ)

private def form_100111111 : CornerBilinear := cornerBilinearOf 2 shift_100111111 mixed_100111111

private theorem check_100111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111111) (cross:=mixed_100111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111111) (ps:=profiles) box_100111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt39 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw146,pw92,pw93] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_10011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_split box_10011111 true check_100111110 check_100111111

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 false check_10011110 check_10011111

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw202 := cornerPower qLo qHi (18512935/33554432:ℚ) (3896228509695,3896228509722) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (48595929/33554432:ℚ) (17986274365233,17986274365307) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw202,pw203,pw202,pw202]⟩

private def pw204 := cornerPower qLo qHi (26047371/33554432:ℚ) (6693855316891,6693855316912) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (41061493/33554432:ℚ) (13771371394252,13771371394285) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (9270155/33554432:ℚ) (1301787987036,1301787987056) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw204,pw205,pw206,pw206]⟩

private def pw207 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(-255193/4194304:ℚ), (1174327/2097152:ℚ), (-9421991/16777216:ℚ)]

private def mixed_1010 : ℚ := (682279/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt43 pt31 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw207,pw116,pw58] (by decide +kernel) (gx:=gap2Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw208 := cornerPower qLo qHi (30409259/33554432:ℚ) (8555635567020,8555635567032) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (36699605/33554432:ℚ) (11525858026542,11525858026556) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (5243435/33554432:ℚ) (527603702750,527603702764) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw208,pw209,pw210,pw210]⟩

private def pw211 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw212 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(-304921/1048576:ℚ), (5067129/8388608:ℚ), (-11350973/16777216:ℚ)]

private def mixed_10110 : ℚ := (263025/1048576:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt44 pt35 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw211,pw212,pw47] (by decide +kernel) (gx:=gap4Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half false false

private def box_1011100 : RayRectangle := box_101110.half true false

private def pw213 := cornerPower qLo qHi (28397847/33554432:ℚ) (7676204248855,7676204248872) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (30322409/33554432:ℚ) (8516939023334,8516939023347) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (3232023/33554432:ℚ) (245042561175,245042561185) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (11620631/33554432:ℚ) (1862484995683,1862484995707) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw27,pw131,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (30988685/33554432:ℚ) (8815454453880,8815454453891) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (27731571/33554432:ℚ) (7392716735579,7392716735597) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1628557/33554432:ℚ) (82688172032,82688172037) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (10017165/33554432:ℚ) (1471928317767,1471928317789) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw43,pw131,![pw217,pw218,pw219,pw220]⟩

private def shift_1011100 : Fin 3 → ℚ := ![(-216633/262144:ℚ), (3184439/4194304:ℚ), (-1721589/2097152:ℚ)]

private def mixed_1011100 : ℚ := (206563/262144:ℚ)

private def form_1011100 : CornerBilinear := cornerBilinearOf 2 shift_1011100 mixed_1011100

private theorem check_1011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011100) (cross:=mixed_1011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011100) (ps:=profiles) box_1011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt46 pt37 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw58,pw46,pw116] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1011101 : RayRectangle := box_101110.half true true

private theorem check_1011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011101 :=
  adaptiveCornerCheck_omitted (r:=box_1011101) (main:=2) ![⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_split box_101110 true check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half false true

private theorem check_101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_omitted (r:=box_101111) (main:=2) ![⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (0,0),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_split box_10111 false check_101110 check_101111

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def pw221 := cornerPower qLo qHi (29538437/33554432:ℚ) (8170576549925,8170576549939) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (8210299/33554432:ℚ) (1073911075481,1073911075500) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (4015995/33554432:ℚ) (345726889270,345726889281) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (25344133/33554432:ℚ) (6409685676437,6409685676460) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (31437243/33554432:ℚ) (9018554617114,9018554617124) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (6311493/33554432:ℚ) (707820307045,707820307060) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (23048635/33554432:ℚ) (5514234062844,5514234062869) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw225,pw226,pw226,pw227]⟩

private def shift_11000000 : Fin 3 → ℚ := ![(269711/2097152:ℚ), (455649/2097152:ℚ), (-5559859/8388608:ℚ)]

private def mixed_11000000 : ℚ := (-71365/262144:ℚ)

private def form_11000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000 mixed_11000000

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000) (cross:=mixed_11000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000) (ps:=profiles) box_11000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt48 pt11 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw44,pw44,pw13] (by decide +kernel) (gx:=gap5Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def pw228 := cornerPower qLo qHi (3815083/4194304:ℚ) (8605367458958,8605367458969) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (903509/4194304:ℚ) (877530133327,877530133344) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (641365/4194304:ℚ) (509772572398,509772572411) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (3028651/4194304:ℚ) (5968557546316,5968557546340) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw57,pw43,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (32301793/33554432:ℚ) (9414803270182,9414803270189) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (9641247/33554432:ℚ) (1385344767453,1385344767475) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (3349791/33554432:ℚ) (259344487406,259344487415) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (21816033/33554432:ℚ) (5054207262632,5054207262658) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw57,pw27,![pw232,pw233,pw234,pw235]⟩

private def gap20Cap : ℚ := 4*(pw91.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw91 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw236 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_110000010 : Fin 3 → ℚ := ![(194727/524288:ℚ), (79891/262144:ℚ), (-11303197/16777216:ℚ)]

private def mixed_110000010 : ℚ := (-323105/131072:ℚ)

private def form_110000010 : CornerBilinear := cornerBilinearOf 2 shift_110000010 mixed_110000010

private theorem check_110000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000010) (cross:=mixed_110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000010) (ps:=profiles) box_110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt33 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw236,pw145,pw45] (by decide +kernel) (gx:=gap20Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_110000011 : RayRectangle := box_11000001.half false true

private def box_1100000110 : RayRectangle := box_110000011.half true false

private def pw237 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (15658049/16777216:ℚ) (8963533811337,8963533811347) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (4264895/16777216:ℚ) (1140895834158,1140895834178) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (2167743/16777216:ℚ) (390323448495,390323448506) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (11463745/16777216:ℚ) (5468367538587,5468367538612) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw57,pw237,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (16276741/16777216:ℚ) (9531338006080,9531338006086) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (3646203/16777216:ℚ) (889941706708,889941706725) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (2597627/16777216:ℚ) (519940391035,519940391048) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (11033861/16777216:ℚ) (5146937453373,5146937453399) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw43,pw237,![pw242,pw243,pw244,pw245]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw92.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw46.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000110 : Fin 3 → ℚ := ![(773607/1048576:ℚ), (573947/1048576:ℚ), (-11877611/16777216:ℚ)]

private def mixed_1100000110 : ℚ := (-320805/65536:ℚ)

private def form_1100000110 : CornerBilinear := cornerBilinearOf 2 shift_1100000110 mixed_1100000110

private theorem check_1100000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000110) (cross:=mixed_1100000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000110) (ps:=profiles) box_1100000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw212,pw72,pw14] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1100000111 : RayRectangle := box_110000011.half true true

private def pw246 := cornerPower qLo qHi (16672013/16777216:ℚ) (9900795976585,9900795976589) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (4299507/16777216:ℚ) (1155605805511,1155605805530) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (2202355/16777216:ℚ) (400247329230,400247329242) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (10380557/16777216:ℚ) (4672362457088,4672362457115) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw43,pw27,![pw246,pw247,pw248,pw249]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw59.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000111 : Fin 3 → ℚ := ![(-774261/1048576:ℚ), (-66135/524288:ℚ), (-609935/1048576:ℚ)]

private def mixed_1100000111 : ℚ := (195151/65536:ℚ)

private def form_1100000111 : CornerBilinear := cornerBilinearOf 2 shift_1100000111 mixed_1100000111

private theorem check_1100000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000111) (cross:=mixed_1100000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000111) (ps:=profiles) box_1100000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt51 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw140,pw145,pw15] (by decide +kernel) (gx:=gap21Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_110000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000011 :=
  adaptiveCornerCheck_split box_110000011 true check_1100000110 check_1100000111

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def box_110000100 : RayRectangle := box_11000010.half true false

private def pw250 := cornerPower qLo qHi (7653691/8388608:ℚ) (8647457111999,8647457112011) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (1259205/8388608:ℚ) (495034251447,495034251460) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (1783493/8388608:ℚ) (859492134638,859492134655) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (6080827/8388608:ℚ) (6005339226376,6005339226399) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw43,pw57,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (32577301/33554432:ℚ) (9542393849016,9542393849022) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (3074283/33554432:ℚ) (226359819160,226359819168) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (9365739/33554432:ℚ) (1323126460918,1323126460939) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (22091541/33554432:ℚ) (5155745324745,5155745324771) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw27,pw57,![pw254,pw255,pw256,pw257]⟩

private def shift_110000100 : Fin 3 → ℚ := ![(265209/1048576:ℚ), (276995/524288:ℚ), (-11380425/16777216:ℚ)]

private def mixed_110000100 : ℚ := (-395803/131072:ℚ)

private def form_110000100 : CornerBilinear := cornerBilinearOf 2 shift_110000100 mixed_110000100

private theorem check_110000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100) (cross:=mixed_110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100) (ps:=profiles) box_110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt55 pt12 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw145,pw236,pw45] (by decide +kernel) (gx:=gap7Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_110000101 : RayRectangle := box_11000010.half true true

private def box_1100001010 : RayRectangle := box_110000101.half false false

private def pw258 := cornerPower qLo qHi (7875589/8388608:ℚ) (9048178509434,9048178509443) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (1037307/8388608:ℚ) (364081518160,364081518171) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (2085883/8388608:ℚ) (1101662926929,1101662926949) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (5778437/8388608:ℚ) (5538944773660,5538944773685) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw237,pw57,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (8162137/8388608:ℚ) (9575492130030,9575492130036) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (1275047/8388608:ℚ) (504941662641,504941662654) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (1799335/8388608:ℚ) (871623926392,871623926410) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (5540697/8388608:ℚ) (5182124444716,5182124444742) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw237,pw43,![pw262,pw263,pw264,pw265]⟩

private def shift_1100001010 : Fin 3 → ℚ := ![(484697/1048576:ℚ), (873523/1048576:ℚ), (-11887311/16777216:ℚ)]

private def mixed_1100001010 : ℚ := (-323713/65536:ℚ)

private def form_1100001010 : CornerBilinear := cornerBilinearOf 2 shift_1100001010 mixed_1100001010

private theorem check_1100001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001010) (cross:=mixed_1100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001010) (ps:=profiles) box_1100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt49 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw72,pw44,pw14] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1100001011 : RayRectangle := box_110000101.half false true

private def box_11000010110 : RayRectangle := box_1100001011.half true false

private def pw266 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (31953825/33554432:ℚ) (9254563482278,9254563482285) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (4746335/33554432:ℚ) (450553448456,450553448468) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (7892063/33554432:ℚ) (1008688347163,1008688347182) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (22516641/33554432:ℚ) (5313872503519,5313872503544) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw237,pw266,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (33065123/33554432:ℚ) (9769859924356,9769859924361) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (3635037/33554432:ℚ) (295208679655,295208679665) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (8877917/33554432:ℚ) (1215573259814,1215573259834) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (21530787/33554432:ℚ) (4949867757423,4949867757449) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw27,pw266,![pw271,pw272,pw273,pw274]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw92.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000010110 : Fin 3 → ℚ := ![(46337/1048576:ℚ), (90939/262144:ℚ), (-10815485/16777216:ℚ)]

private def mixed_11000010110 : ℚ := (-36353/32768:ℚ)

private def form_11000010110 : CornerBilinear := cornerBilinearOf 2 shift_11000010110 mixed_11000010110

private theorem check_11000010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010110) (cross:=mixed_11000010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010110) (ps:=profiles) box_11000010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt56 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw145,pw212,pw29] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11000010111 : RayRectangle := box_1100001011.half true true

private def box_110000101110 : RayRectangle := box_11000010111.half false false

private def pw275 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (16324043/16777216:ℚ) (9575277368544,9575277368549) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (2026037/16777216:ℚ) (350662623017,350662623028) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (4123189/16777216:ℚ) (1081400359814,1081400359833) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (11081163/16777216:ℚ) (5181953229734,5181953229760) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw275,pw266,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower qLo qHi (33097989/33554432:ℚ) (9785256007907,9785256007911) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (4650747/33554432:ℚ) (436256697450,436256697462) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (7796475/33554432:ℚ) (989393337290,989393337309) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (21563653/33554432:ℚ) (4961848765093,4961848765119) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw275,pw43,![pw280,pw281,pw282,pw283]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw59.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw82.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000101110 : Fin 3 → ℚ := ![(-904433/524288:ℚ), (-1639355/524288:ℚ), (-2260057/8388608:ℚ)]

private def mixed_110000101110 : ℚ := (61205/4096:ℚ)

private def form_110000101110 : CornerBilinear := cornerBilinearOf 2 shift_110000101110 mixed_110000101110

private theorem check_110000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000101110) (cross:=mixed_110000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000101110) (ps:=profiles) box_110000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt58 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw145,pw44,pw15] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_110000101111 : RayRectangle := box_11000010111.half false true

private def box_1100001011110 : RayRectangle := box_110000101111.half true false

private def pw284 := cornerPower qLo qHi (7/64:ℚ) (299723761657,299723761667) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (8218841/8388608:ℚ) (9681142403492,9681142403497) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (1087271/8388608:ℚ) (392265581314,392265581326) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (2004775/8388608:ℚ) (1034543734061,1034543734080) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (5466329/8388608:ℚ) (5072315665915,5072315665941) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw275,pw284,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (33301139/33554432:ℚ) (9880620058863,9880620058867) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (3923309/33554432:ℚ) (333165950605,333165950616) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (8641901/33554432:ℚ) (1164754062151,1164754062171) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (21242515/33554432:ℚ) (4845239753696,4845239753723) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw27,pw284,![pw289,pw290,pw291,pw292]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (7/32:ℚ) (1/4:ℚ) pw72.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((7/32:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw293 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (7/64:ℚ) pw82.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((7/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001011110 : Fin 3 → ℚ := ![(159679/524288:ℚ), (3001/8192:ℚ), (-11954939/16777216:ℚ)]

private def mixed_1100001011110 : ℚ := (-4369/4096:ℚ)

private def form_1100001011110 : CornerBilinear := cornerBilinearOf 2 shift_1100001011110 mixed_1100001011110

private theorem check_1100001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001011110) (cross:=mixed_1100001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001011110) (ps:=profiles) box_1100001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt60 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw145,pw212,pw15] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_1100001011111 : RayRectangle := box_110000101111.half true true

private def pw294 := cornerPower qLo qHi (16766115/16777216:ℚ) (9989514789952,9989514789955) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (2108253/16777216:ℚ) (373482507964,373482507975) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (4205405/16777216:ℚ) (1115775713354,1115775713374) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (10474659/16777216:ℚ) (4739672868481,4739672868508) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw27,pw43,![pw294,pw295,pw296,pw297]⟩

private def pw298 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (7/64:ℚ) (1/8:ℚ) pw298.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((7/64:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw298 (B:=(7/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001011111 : Fin 3 → ℚ := ![(157775/524288:ℚ), (98781/262144:ℚ), (-5987091/8388608:ℚ)]

private def mixed_1100001011111 : ℚ := (-4233/4096:ℚ)

private def form_1100001011111 : CornerBilinear := cornerBilinearOf 2 shift_1100001011111 mixed_1100001011111

private theorem check_1100001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001011111) (cross:=mixed_1100001011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001011111) (ps:=profiles) box_1100001011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt62 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw145,pw212,pw47] (by decide +kernel) (gx:=gap27Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_110000101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000101111 :=
  adaptiveCornerCheck_split box_110000101111 true check_1100001011110 check_1100001011111

private theorem check_11000010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010111 :=
  adaptiveCornerCheck_split box_11000010111 false check_110000101110 check_110000101111

private theorem check_1100001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001011 :=
  adaptiveCornerCheck_split box_1100001011 true check_11000010110 check_11000010111

private theorem check_110000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_split box_110000101 false check_1100001010 check_1100001011

private theorem check_11000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private def box_110000110 : RayRectangle := box_11000011.half false false

private def box_1100001100 : RayRectangle := box_110000110.half true false

private def box_11000011000 : RayRectangle := box_1100001100.half true false

private def pw299 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (3984101/4194304:ℚ) (9217400894865,9217400894873) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (865563/4194304:ℚ) (819838228048,819838228064) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (734491/4194304:ℚ) (631976594706,631976594720) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (2804453/4194304:ℚ) (5283600221116,5283600221141) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw43,pw299,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower qLo qHi (33064715/33554432:ℚ) (9769668852914,9769668852918) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (5732597/33554432:ℚ) (607718121627,607718121642) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (6781173/33554432:ℚ) (793104856584,793104856600) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (21530379/33554432:ℚ) (4949719091839,4949719091866) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw237,pw299,![pw304,pw305,pw306,pw307]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw46.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000011000 : Fin 3 → ℚ := ![(-240321/1048576:ℚ), (49927/524288:ℚ), (-10339973/16777216:ℚ)]

private def mixed_11000011000 : ℚ := (9699/16384:ℚ)

private def form_11000011000 : CornerBilinear := cornerBilinearOf 2 shift_11000011000 mixed_11000011000

private theorem check_11000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011000) (cross:=mixed_11000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011000) (ps:=profiles) box_11000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt66 pt58 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw72,pw72,pw15] (by decide +kernel) (gx:=gap22Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_11000011001 : RayRectangle := box_1100001100.half true true

private def box_110000110010 : RayRectangle := box_11000011001.half false false

private def pw308 := cornerPower qLo qHi (16292193/16777216:ℚ) (9545683340047,9545683340053) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (3106463/16777216:ℚ) (690380212179,690380212195) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (11049313/16777216:ℚ) (5158366312702,5158366312728) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw299,pw299,![pw308,pw309,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (2063569/2097152:ℚ) (9747381505913,9747381505918) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (426799/2097152:ℚ) (801948722281,801948722298) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (361263/2097152:ℚ) (615737294024,615737294039) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (1342673/2097152:ℚ) (4932382085643,4932382085670) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw299,pw237,![pw311,pw312,pw313,pw314]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (3/16:ℚ) pw145.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000110010 : Fin 3 → ℚ := ![(-713535/262144:ℚ), (-574105/262144:ℚ), (-1943395/8388608:ℚ)]

private def mixed_110000110010 : ℚ := (61989/4096:ℚ)

private def form_110000110010 : CornerBilinear := cornerBilinearOf 2 shift_110000110010 mixed_110000110010

private theorem check_110000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000110010) (cross:=mixed_110000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000110010) (ps:=profiles) box_110000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt53 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw72,pw59,pw15] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_110000110011 : RayRectangle := box_11000011001.half false true

private def pw315 := cornerPower qLo qHi (33465045/33554432:ℚ) (9957810456793,9957810456797) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (6380843/33554432:ℚ) (720186833772,720186833788) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (20882133/33554432:ℚ) (4715603646442,4715603646468) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw237,pw237,![pw315,pw316,pw316,pw317]⟩

private def shift_110000110011 : Fin 3 → ℚ := ![(-117981/524288:ℚ), (-35185/262144:ℚ), (-10432235/16777216:ℚ)]

private def mixed_110000110011 : ℚ := (8097/4096:ℚ)

private def form_110000110011 : CornerBilinear := cornerBilinearOf 2 shift_110000110011 mixed_110000110011

private theorem check_110000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000110011) (cross:=mixed_110000110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000110011) (ps:=profiles) box_110000110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt67 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw72,pw72,pw15] (by decide +kernel) (gx:=gap31Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_11000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011001 :=
  adaptiveCornerCheck_split box_11000011001 false check_110000110010 check_110000110011

private theorem check_1100001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001100 :=
  adaptiveCornerCheck_split box_1100001100 true check_11000011000 check_11000011001

private def box_1100001101 : RayRectangle := box_110000110.half true true

private def box_11000011010 : RayRectangle := box_1100001101.half false false

private def box_110000110100 : RayRectangle := box_11000011010.half true false

private def pw318 := cornerPower qLo qHi (32955951/33554432:ℚ) (9718782538411,9718782538416) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (7938513/33554432:ℚ) (1018114132287,1018114132305) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (4792785/33554432:ℚ) (457562065044,457562065056) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (21421615/33554432:ℚ) (4910146869562,4910146869589) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw43,pw275,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower qLo qHi (16717479/16777216:ℚ) (9943624583077,9943624583080) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (3729753/16777216:ℚ) (922478743320,922478743338) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (2681177/16777216:ℚ) (546694523313,546694523327) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (10426023/16777216:ℚ) (4704839558805,4704839558831) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw299,pw275,![pw322,pw323,pw324,pw325]⟩

private def shift_110000110100 : Fin 3 → ℚ := ![(9561/32768:ℚ), (183359/524288:ℚ), (-2969051/4194304:ℚ)]

private def mixed_110000110100 : ℚ := (-15385/16384:ℚ)

private def form_110000110100 : CornerBilinear := cornerBilinearOf 2 shift_110000110100 mixed_110000110100

private theorem check_110000110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000110100) (cross:=mixed_110000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000110100) (ps:=profiles) box_110000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt71 pt69 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw44,pw59,pw15] (by decide +kernel) (gx:=gap30Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_110000110101 : RayRectangle := box_11000011010.half true true

private theorem check_110000110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000110101 :=
  adaptiveCornerCheck_omitted (r:=box_110000110101) (main:=2) ![⟨(446386514298,446386514310),
    (2962962962958,2962962963027),
    (3376097236044,3376097236114)⟩,⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (7371682281898,7371682281942),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011010 :=
  adaptiveCornerCheck_split box_11000011010 true check_110000110100 check_110000110101

private def box_11000011011 : RayRectangle := box_1100001101.half false true

private def box_110000110110 : RayRectangle := box_11000011011.half true false

private def box_1100001101100 : RayRectangle := box_110000110110.half false false

private def box_11000011011000 : RayRectangle := box_1100001101100.half true false

private def pw326 := cornerPower qLo qHi (13/64:ℚ) (799522910413,799522910430) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (33227857/33554432:ℚ) (9846180171965,9846180171969) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (7142319/33554432:ℚ) (861086575748,861086575765) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (5569455/33554432:ℚ) (580535520165,580535520180) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (21169233/33554432:ℚ) (4818773832741,4818773832768) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw299,pw326,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower qLo qHi (11/64:ℚ) (613537095697,613537095711) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (16621495/16777216:ℚ) (9853288497556,9853288497560) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (3301449/16777216:ℚ) (760312655733,760312655749) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (3039305/16777216:ℚ) (666874372874,666874372890) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (10592183/16777216:ℚ) (4824234757953,4824234757980) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw331,pw237,![pw332,pw333,pw334,pw335]⟩

private def pw336 := cornerPower qLo qHi (33457533/33554432:ℚ) (9954267886326,9954267886330) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (6912643/33554432:ℚ) (817613575927,817613575944) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (5864067/33554432:ℚ) (629955864778,629955864793) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (20874621/33554432:ℚ) (4712915262398,4712915262425) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw331,pw326,![pw336,pw337,pw338,pw339]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (11/64:ℚ) pw145.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((11/64:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (13/64:ℚ) pw59.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((13/64:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000011011000 : Fin 3 → ℚ := ![(40869/131072:ℚ), (89291/262144:ℚ), (-1488349/2097152:ℚ)]

private def mixed_11000011011000 : ℚ := (-1895/2048:ℚ)

private def form_11000011011000 : CornerBilinear := cornerBilinearOf 2 shift_11000011011000 mixed_11000011011000

private theorem check_11000011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011011000) (cross:=mixed_11000011011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011011000) (ps:=profiles) box_11000011011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw72,pw59,pw47] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_11000011011001 : RayRectangle := box_1100001101100.half true true

private theorem check_11000011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011011001 :=
  adaptiveCornerCheck_omitted (r:=box_11000011011001) (main:=2) ![⟨(569926980189,569926980203),
    (3376097236044,3376097236114),
    (3569670374969,3569670375039)⟩,⟨(848807304047,848807304064),
    (3936112789734,3936112789804),
    (4110497302741,4110497302810)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (7484547983565,7484547983607),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001101100 :=
  adaptiveCornerCheck_split box_1100001101100 true check_11000011011000 check_11000011011001

private def box_1100001101101 : RayRectangle := box_110000110110.half false true

private theorem check_1100001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001101101 :=
  adaptiveCornerCheck_omitted (r:=box_1100001101101) (main:=2) ![⟨(658322613190,658322613205),
    (3569670374969,3569670375039),
    (3756064194031,3756064194101)⟩,⟨(799522910413,799522910430),
    (3756064194031,3756064194101),
    (4110497302741,4110497302810)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4653920894091,4653920894118),
    (7371682281898,7371682281942),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000110110 :=
  adaptiveCornerCheck_split box_110000110110 false check_1100001101100 check_1100001101101

private def box_110000110111 : RayRectangle := box_11000011011.half true true

private theorem check_110000110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000110111 :=
  adaptiveCornerCheck_omitted (r:=box_110000110111) (main:=2) ![⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011011 :=
  adaptiveCornerCheck_split box_11000011011 true check_110000110110 check_110000110111

private theorem check_1100001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001101 :=
  adaptiveCornerCheck_split box_1100001101 false check_11000011010 check_11000011011

private theorem check_110000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000110 :=
  adaptiveCornerCheck_split box_110000110 true check_1100001100 check_1100001101

private def box_110000111 : RayRectangle := box_11000011.half false true

private def box_1100001110 : RayRectangle := box_110000111.half true false

private def box_11000011100 : RayRectangle := box_1100001110.half false false

private def box_110000111000 : RayRectangle := box_11000011100.half true false

private def box_1100001110000 : RayRectangle := box_110000111000.half false false

private def pw340 := cornerPower qLo qHi (16437585/16777216:ℚ) (9681051856086,9681051856092) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (2436783/16777216:ℚ) (469845533591,469845533603) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (3747503/16777216:ℚ) (929446569904,929446569922) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (10932561/16777216:ℚ) (5072244336262,5072244336288) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw326,pw43,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (4162405/4194304:ℚ) (9879727037549,9879727037553) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (687259/4194304:ℚ) (568786656132,568786656146) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (883867/4194304:ℚ) (847486284092,847486284109) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (2655077/4194304:ℚ) (4844553251487,4844553251514) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw326,pw299,![pw344,pw345,pw346,pw347]⟩

private def shift_1100001110000 : Fin 3 → ℚ := ![(33567/131072:ℚ), (202957/524288:ℚ), (-741659/1048576:ℚ)]

private def mixed_1100001110000 : ℚ := (-7903/8192:ℚ)

private def form_1100001110000 : CornerBilinear := cornerBilinearOf 2 shift_1100001110000 mixed_1100001110000

private theorem check_1100001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001110000) (cross:=mixed_1100001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001110000) (ps:=profiles) box_1100001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt67 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw59,pw44,pw15] (by decide +kernel) (gx:=gap33Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_1100001110001 : RayRectangle := box_110000111000.half false true

private def box_11000011100010 : RayRectangle := box_1100001110001.half true false

private def pw348 := cornerPower qLo qHi (9/64:ℚ) (446386514298,446386514310) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (33089299/33554432:ℚ) (9781184305767,9781184305771) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (5183725/33554432:ℚ) (518112815475,518112815488) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (7280877/33554432:ℚ) (887712756112,887712756129) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (21554963/33554432:ℚ) (4958679863439,4958679863465) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw326,pw348,![pw349,pw350,pw351,pw352]⟩

private def pw353 := cornerPower qLo qHi (33316155/33554432:ℚ) (9887682512862,9887682512866) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (4956869/33554432:ℚ) (482637831908,482637831921) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (7578309/33554432:ℚ) (945872857621,945872857639) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (21257531/33554432:ℚ) (4850669410277,4850669410304) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw275,pw348,![pw353,pw354,pw355,pw356]⟩

private def pw357 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (13/64:ℚ) (7/32:ℚ) pw357.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((13/64:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw357 (B:=(13/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (9/64:ℚ) pw46.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((9/64:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000011100010 : Fin 3 → ℚ := ![(71621/262144:ℚ), (6281/16384:ℚ), (-11908123/16777216:ℚ)]

private def mixed_11000011100010 : ℚ := (-4037/4096:ℚ)

private def form_11000011100010 : CornerBilinear := cornerBilinearOf 2 shift_11000011100010 mixed_11000011100010

private theorem check_11000011100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011100010) (cross:=mixed_11000011100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011100010) (ps:=profiles) box_11000011100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt78 pt62 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw145,pw44,pw47] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_11000011100011 : RayRectangle := box_1100001110001.half true true

private def pw358 := cornerPower qLo qHi (16765019/16777216:ℚ) (9988479807002,9988479807005) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (2633637/16777216:ℚ) (531410640092,531410640105) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (3682213/16777216:ℚ) (903912266235,903912266253) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (10473563/16777216:ℚ) (4738886864531,4738886864558) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw275,pw299,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (9/64:ℚ) (5/32:ℚ) pw362.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((9/64:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw362 (B:=(9/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000011100011 : Fin 3 → ℚ := ![(35383/131072:ℚ), (103449/262144:ℚ), (-2983675/4194304:ℚ)]

private def mixed_11000011100011 : ℚ := (-1971/2048:ℚ)

private def form_11000011100011 : CornerBilinear := cornerBilinearOf 2 shift_11000011100011 mixed_11000011100011

private theorem check_11000011100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011100011) (cross:=mixed_11000011100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011100011) (ps:=profiles) box_11000011100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt77 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw59,pw44,pw47] (by decide +kernel) (gx:=gap34Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_1100001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001110001 :=
  adaptiveCornerCheck_split box_1100001110001 true check_11000011100010 check_11000011100011

private theorem check_110000111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000111000 :=
  adaptiveCornerCheck_split box_110000111000 false check_1100001110000 check_1100001110001

private def box_110000111001 : RayRectangle := box_11000011100.half true true

private def box_1100001110010 : RayRectangle := box_110000111001.half false false

private def box_11000011100100 : RayRectangle := box_1100001110010.half true false

private def pw363 := cornerPower qLo qHi (16633397/16777216:ℚ) (9864473626385,9864473626389) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (3027403/16777216:ℚ) (662739989928,662739989943) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (3289547/16777216:ℚ) (755972871225,755972871241) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (10604085/16777216:ℚ) (4832829336407,4832829336433) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw237,pw331,![pw363,pw364,pw365,pw366]⟩

private def pw367 := cornerPower qLo qHi (33505145/33554432:ℚ) (9976729011778,9976729011781) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (5816455/33554432:ℚ) (621868390919,621868390933) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (6865031/33554432:ℚ) (808705933612,808705933628) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (20922233/33554432:ℚ) (4729964147417,4729964147444) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw326,pw331,![pw367,pw368,pw369,pw370]⟩

private def shift_11000011100100 : Fin 3 → ℚ := ![(65879/262144:ℚ), (105977/262144:ℚ), (-11911529/16777216:ℚ)]

private def mixed_11000011100100 : ℚ := (-1913/2048:ℚ)

private def form_11000011100100 : CornerBilinear := cornerBilinearOf 2 shift_11000011100100 mixed_11000011100100

private theorem check_11000011100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011100100) (cross:=mixed_11000011100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011100100) (ps:=profiles) box_11000011100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt81 pt77 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw59,pw72,pw47] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_11000011100101 : RayRectangle := box_1100001110010.half true true

private theorem check_11000011100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011100101 :=
  adaptiveCornerCheck_omitted (r:=box_11000011100101) (main:=2) ![⟨(751335153259,751335153276),
    (3756064194031,3756064194101),
    (3936112789734,3936112789804)⟩,⟨(658322613190,658322613205),
    (3569670374969,3569670375039),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (7484547983565,7484547983607),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001110010 :=
  adaptiveCornerCheck_split box_1100001110010 true check_11000011100100 check_11000011100101

private def box_1100001110011 : RayRectangle := box_110000111001.half false true

private theorem check_1100001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001110011 :=
  adaptiveCornerCheck_omitted (r:=box_1100001110011) (main:=2) ![⟨(848807304047,848807304064),
    (3936112789734,3936112789804),
    (4110497302741,4110497302810)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4653920894091,4653920894118),
    (7371682281898,7371682281942),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000111001 :=
  adaptiveCornerCheck_split box_110000111001 false check_1100001110010 check_1100001110011

private theorem check_11000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011100 :=
  adaptiveCornerCheck_split box_11000011100 true check_110000111000 check_110000111001

private def box_11000011101 : RayRectangle := box_1100001110.half false true

private def box_110000111010 : RayRectangle := box_11000011101.half true false

private def box_1100001110100 : RayRectangle := box_110000111010.half true false

private def box_11000011101000 : RayRectangle := box_1100001110100.half false false

private def pw371 := cornerPower qLo qHi (15/64:ℚ) (1003074095170,1003074095188) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (16658505/16777216:ℚ) (9888084699841,9888084699844) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (2215863/16777216:ℚ) (404145213066,404145213078) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (4050871/16777216:ℚ) (1051492897470,1051492897489) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (10629193/16777216:ℚ) (4850978638462,4850978638488) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw371,pw43,![pw372,pw373,pw374,pw375]⟩

private def pw376 := cornerPower qLo qHi (33539261/33554432:ℚ) (9992834840376,9992834840380) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (4733763/33554432:ℚ) (448663392838,448663392850) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (7879491/33554432:ℚ) (1006142763439,1006142763457) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (20956349/33554432:ℚ) (4742194358163,4742194358190) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw371,pw348,![pw376,pw377,pw378,pw379]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (7/32:ℚ) (15/64:ℚ) pw72.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((7/32:ℚ):ℝ) ((15/64:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000011101000 : Fin 3 → ℚ := ![(75803/262144:ℚ), (6323/16384:ℚ), (-11966671/16777216:ℚ)]

private def mixed_11000011101000 : ℚ := (-4085/4096:ℚ)

private def form_11000011101000 : CornerBilinear := cornerBilinearOf 2 shift_11000011101000 mixed_11000011101000

private theorem check_11000011101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011101000) (cross:=mixed_11000011101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011101000) (ps:=profiles) box_11000011101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt79 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw145,pw44,pw47] (by decide +kernel) (gx:=gap37Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_11000011101001 : RayRectangle := box_1100001110100.half false true

private theorem check_11000011101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011101001 :=
  adaptiveCornerCheck_omitted (r:=box_11000011101001) (main:=2) ![⟨(1056582897622,1056582897641),
    (4279782806063,4279782806133),
    (4444444444440,4444444444509)⟩,⟨(407724319354,407724319366),
    (2962962962958,2962962963027),
    (3174304101681,3174304101751)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (7484547983565,7484547983607),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001110100 :=
  adaptiveCornerCheck_split box_1100001110100 false check_11000011101000 check_11000011101001

private def box_1100001110101 : RayRectangle := box_110000111010.half true true

private theorem check_1100001110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001110101 :=
  adaptiveCornerCheck_omitted (r:=box_1100001110101) (main:=2) ![⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(486326261651,486326261664),
    (3174304101681,3174304101751),
    (3376097236044,3376097236114)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4653920894091,4653920894118),
    (7371682281898,7371682281942),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000111010 :=
  adaptiveCornerCheck_split box_110000111010 true check_1100001110100 check_1100001110101

private def box_110000111011 : RayRectangle := box_11000011101.half true true

private theorem check_110000111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000111011 :=
  adaptiveCornerCheck_omitted (r:=box_110000111011) (main:=2) ![⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011101 :=
  adaptiveCornerCheck_split box_11000011101 true check_110000111010 check_110000111011

private theorem check_1100001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001110 :=
  adaptiveCornerCheck_split box_1100001110 false check_11000011100 check_11000011101

private def box_1100001111 : RayRectangle := box_110000111.half true true

private theorem check_1100001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001111 :=
  adaptiveCornerCheck_omitted (r:=box_1100001111) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000111 :=
  adaptiveCornerCheck_split box_110000111 true check_1100001110 check_1100001111

private theorem check_11000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_split box_11000011 false check_110000110 check_110000111

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half false false

private def box_110001000 : RayRectangle := box_11000100.half true false

private def box_1100010000 : RayRectangle := box_110001000.half false false

private def pw380 := cornerPower qLo qHi (496113/524288:ℚ) (9161737467012,9161737467020) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (159247/524288:ℚ) (1512808767509,1512808767531) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (44559/524288:ℚ) (200948373029,200948373037) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (348657/524288:ℚ) (5238292809477,5238292809502) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw91,pw27,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (32953509/33554432:ℚ) (9717641150536,9717641150541) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (13183835/33554432:ℚ) (2274928877922,2274928877948) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1649499/33554432:ℚ) (84379800741,84379800747) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (19322021/33554432:ℚ) (4169545349068,4169545349095) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw91,pw94,![pw384,pw385,pw386,pw387]⟩

private def gap38Cap : ℚ := 4*(pw114.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw114 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw388 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_1100010000 : Fin 3 → ℚ := ![(-432295/524288:ℚ), (793969/2097152:ℚ), (-11612879/16777216:ℚ)]

private def mixed_1100010000 : ℚ := (50453/32768:ℚ)

private def form_1100010000 : CornerBilinear := cornerBilinearOf 2 shift_1100010000 mixed_1100010000

private theorem check_1100010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100010000) (cross:=mixed_1100010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100010000) (ps:=profiles) box_1100010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt41 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw388,pw82,pw15] (by decide +kernel) (gx:=gap38Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1100010001 : RayRectangle := box_110001000.half false true

private def box_11000100010 : RayRectangle := box_1100010001.half true false

private def pw389 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (16191421/16777216:ℚ) (9452272068120,9452272068126) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (5828675/16777216:ℚ) (1871821276732,1871821276756) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (1110083/16777216:ℚ) (135129939221,135129939228) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (10424253/16777216:ℚ) (4703573666290,4703573666317) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw91,pw389,![pw390,pw391,pw392,pw393]⟩

private def pw394 := cornerPower qLo qHi (16484755/16777216:ℚ) (9725120898718,9725120898723) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (5535341/16777216:ℚ) (1724729003282,1724729003305) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (1341037/16777216:ℚ) (182328146655,182328146663) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (10193299/16777216:ℚ) (4539478674499,4539478674526) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw57,pw389,![pw394,pw395,pw396,pw397]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw115.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw44.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000100010 : Fin 3 → ℚ := ![(118155/524288:ℚ), (453073/1048576:ℚ), (-12041443/16777216:ℚ)]

private def mixed_11000100010 : ℚ := (-36107/32768:ℚ)

private def form_11000100010 : CornerBilinear := cornerBilinearOf 2 shift_11000100010 mixed_11000100010

private theorem check_11000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000100010) (cross:=mixed_11000100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000100010) (ps:=profiles) box_11000100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt87 pt51 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw113,pw46,pw15] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_11000100011 : RayRectangle := box_1100010001.half true true

private theorem check_11000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000100011 :=
  adaptiveCornerCheck_omitted (r:=box_11000100011) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4560896427484,4560896427511),
    (7142184228789,7142184228836),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100010001 :=
  adaptiveCornerCheck_split box_1100010001 true check_11000100010 check_11000100011

private theorem check_110001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001000 :=
  adaptiveCornerCheck_split box_110001000 false check_1100010000 check_1100010001

private def box_110001001 : RayRectangle := box_11000100.half true true

private theorem check_110001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001001 :=
  adaptiveCornerCheck_omitted (r:=box_110001001) (main:=2) ![⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000100 :=
  adaptiveCornerCheck_split box_11000100 true check_110001000 check_110001001

private def box_11000101 : RayRectangle := box_1100010.half false true

private def box_110001010 : RayRectangle := box_11000101.half true false

private def box_1100010100 : RayRectangle := box_110001010.half true false

private def box_11000101000 : RayRectangle := box_1100010100.half false false

private def box_110001010000 : RayRectangle := box_11000101000.half true false

private def pw398 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (16321449/16777216:ℚ) (9572865839979,9572865839985) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (5174359/16777216:ℚ) (1549889602646,1549889602668) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (1504343/16777216:ℚ) (218752501926,218752501934) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (10554281/16777216:ℚ) (4796902904282,4796902904309) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw57,pw398,![pw399,pw400,pw401,pw402]⟩

private def pw403 := cornerPower qLo qHi (32832227/33554432:ℚ) (9661016367995,9661016368001) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (9110813/33554432:ℚ) (1266501501882,1266501501902) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (3867933/33554432:ℚ) (325743479008,325743479019) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (21297891/33554432:ℚ) (4865274359229,4865274359255) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw266,pw27,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower qLo qHi (4148769/4194304:ℚ) (9828477484680,9828477484684) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (1225183/4194304:ℚ) (1422009893612,1422009893634) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (438751/4194304:ℚ) (279277878126,279277878136) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (2575905/4194304:ℚ) (4617594484251,4617594484278) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw266,pw398,![pw407,pw408,pw409,pw410]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw44.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110001010000 : Fin 3 → ℚ := ![(64207/262144:ℚ), (216823/524288:ℚ), (-12003989/16777216:ℚ)]

private def mixed_110001010000 : ℚ := (-4205/4096:ℚ)

private def form_110001010000 : CornerBilinear := cornerBilinearOf 2 shift_110001010000 mixed_110001010000

private theorem check_110001010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001010000) (cross:=mixed_110001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001010000) (ps:=profiles) box_110001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt89 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw140,pw46,pw47] (by decide +kernel) (gx:=gap24Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_110001010001 : RayRectangle := box_11000101000.half true true

private theorem check_110001010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001010001 :=
  adaptiveCornerCheck_omitted (r:=box_110001010001) (main:=2) ![⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (7371682281898,7371682281942),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000101000 :=
  adaptiveCornerCheck_split box_11000101000 true check_110001010000 check_110001010001

private def box_11000101001 : RayRectangle := box_1100010100.half false true

private theorem check_11000101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000101001 :=
  adaptiveCornerCheck_omitted (r:=box_11000101001) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4560896427484,4560896427511),
    (7142184228789,7142184228836),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100010100 :=
  adaptiveCornerCheck_split box_1100010100 false check_11000101000 check_11000101001

private def box_1100010101 : RayRectangle := box_110001010.half true true

private theorem check_1100010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100010101 :=
  adaptiveCornerCheck_omitted (r:=box_1100010101) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001010 :=
  adaptiveCornerCheck_split box_110001010 true check_1100010100 check_1100010101

private def box_110001011 : RayRectangle := box_11000101.half true true

private theorem check_110001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001011 :=
  adaptiveCornerCheck_omitted (r:=box_110001011) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (5634096291049,5634096291111),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000101 :=
  adaptiveCornerCheck_split box_11000101 true check_110001010 check_110001011

private theorem check_1100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_split box_1100010 false check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private theorem check_1100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_omitted (r:=box_1100011) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def box_1100100000 : RayRectangle := box_110010000.half true false

private def box_11001000000 : RayRectangle := box_1100100000.half false false

private def pw411 := cornerPower qLo qHi (31821979/33554432:ℚ) (9194113760662,9194113760670) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (2781029/33554432:ℚ) (193104646696,193104646704) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (10121061/33554432:ℚ) (1496198511152,1496198511174) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (22384795/33554432:ℚ) (5264640393201,5264640393227) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw27,pw91,![pw411,pw412,pw413,pw414]⟩

private def pw415 := cornerPower qLo qHi (4022955/4194304:ℚ) (9360279829076,9360279829084) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (171349/4194304:ℚ) (62927202409,62927202415) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (1482069/4194304:ℚ) (1922770472151,1922770472175) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (2712235/4194304:ℚ) (5010890897448,5010890897474) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw389,pw3,![pw415,pw416,pw417,pw418]⟩

private def pw419 := cornerPower qLo qHi (32769669/33554432:ℚ) (9631856727559,9631856727564) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (1833339/33554432:ℚ) (99763934068,99763934074) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (11270523/33554432:ℚ) (1774334673725,1774334673748) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (21235333/33554432:ℚ) (4842643597724,4842643597751) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw389,pw91,![pw419,pw420,pw421,pw422]⟩

private def shift_11001000000 : Fin 3 → ℚ := ![(156045/1048576:ℚ), (107027/262144:ℚ), (-10943769/16777216:ℚ)]

private def mixed_11001000000 : ℚ := (-55159/32768:ℚ)

private def form_11001000000 : CornerBilinear := cornerBilinearOf 2 shift_11001000000 mixed_11001000000

private theorem check_11001000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000000) (cross:=mixed_11001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000000) (ps:=profiles) box_11001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw82,pw113,pw15] (by decide +kernel) (gx:=gap40Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_11001000001 : RayRectangle := box_1100100000.half false true

private def box_110010000010 : RayRectangle := box_11001000001.half true false

private def pw423 := cornerPower qLo qHi (32480941/33554432:ℚ) (9497696477632,9497696477639) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (1597779/33554432:ℚ) (80225048455,80225048461) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (11559251/33554432:ℚ) (1846916845835,1846916845859) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (21470893/33554432:ℚ) (4928061437925,4928061437951) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw389,pw114,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower qLo qHi (33077961/33554432:ℚ) (9775872822822,9775872822826) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (1000759/33554432:ℚ) (38217818058,38217818062) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (13059383/33554432:ℚ) (2240986314487,2240986314512) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (19970761/33554432:ℚ) (4393598184670,4393598184698) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw94,pw114,![pw427,pw428,pw429,pw430]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw140.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := 4*(pw293.cert.values.hi)

private theorem gap43 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_uniform pw293 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110010000010 : Fin 3 → ℚ := ![(482303/1048576:ℚ), (59289/131072:ℚ), (-12575059/16777216:ℚ)]

private def mixed_110010000010 : ℚ := (-30747/16384:ℚ)

private def form_110010000010 : CornerBilinear := cornerBilinearOf 2 shift_110010000010 mixed_110010000010

private theorem check_110010000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010000010) (cross:=mixed_110010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010000010) (ps:=profiles) box_110010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt95 pt19 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw92,pw60,pw47] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_110010000011 : RayRectangle := box_11001000001.half true true

private def pw431 := cornerPower qLo qHi (33394871/33554432:ℚ) (9924735358147,9924735358150) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (1208137/33554432:ℚ) (51510374857,51510374862) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (12742473/33554432:ℚ) (2155407251059,2155407251085) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (19763383/33554432:ℚ) (4321506618052,4321506618080) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw94,pw91,![pw431,pw432,pw433,pw434]⟩

private def pw435 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw435.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw435 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010000011 : Fin 3 → ℚ := ![(239869/524288:ℚ), (57163/131072:ℚ), (-12570807/16777216:ℚ)]

private def mixed_110010000011 : ℚ := (-14091/8192:ℚ)

private def form_110010000011 : CornerBilinear := cornerBilinearOf 2 shift_110010000011 mixed_110010000011

private theorem check_110010000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010000011) (cross:=mixed_110010000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010000011) (ps:=profiles) box_110010000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt94 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw92,pw60,pw47] (by decide +kernel) (gx:=gap42Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_11001000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001000001 :=
  adaptiveCornerCheck_split box_11001000001 true check_110010000010 check_110010000011

private theorem check_1100100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100000 :=
  adaptiveCornerCheck_split box_1100100000 false check_11001000000 check_11001000001

private def box_1100100001 : RayRectangle := box_110010000.half true true

private def box_11001000010 : RayRectangle := box_1100100001.half false false

private def pw436 := cornerPower qLo qHi (8331027/8388608:ℚ) (9891423790457,9891423790461) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (581869/8388608:ℚ) (145627347253,145627347260) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (2679021/8388608:ℚ) (1637993763446,1637993763469) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (5185299/8388608:ℚ) (4665259671673,4665259671700) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw389,pw57,![pw436,pw437,pw438,pw439]⟩

private def shift_11001000010 : Fin 3 → ℚ := ![(-99997/1048576:ℚ), (-517283/262144:ℚ), (-9695149/16777216:ℚ)]

private def mixed_11001000010 : ℚ := (200883/32768:ℚ)

private def form_11001000010 : CornerBilinear := cornerBilinearOf 2 shift_11001000010 mixed_11001000010

private theorem check_11001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000010) (cross:=mixed_11001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000010) (ps:=profiles) box_11001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt56 pt94 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw82,pw236,pw15] (by decide +kernel) (gx:=gap40Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_11001000011 : RayRectangle := box_1100100001.half false true

private def box_110010000110 : RayRectangle := box_11001000011.half false false

private def box_1100100001100 : RayRectangle := box_110010000110.half true false

private def pw440 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (16525263/16777216:ℚ) (9763024826901,9763024826906) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (1038385/16777216:ℚ) (121560464515,121560464522) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (5494833/16777216:ℚ) (1704766970045,1704766970068) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (10495951/16777216:ℚ) (4754952116325,4754952116352) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw389,pw440,![pw441,pw442,pw443,pw444]⟩

private def pw445 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (4136579/4194304:ℚ) (9782745909991,9782745909996) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (188797/4194304:ℚ) (73381530634,73381530639) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (1499517/4194304:ℚ) (1958771432542,1958771432566) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (2563715/4194304:ℚ) (4583007975820,4583007975847) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw445,pw91,![pw446,pw447,pw448,pw449]⟩

private def pw450 := cornerPower qLo qHi (8346487/8388608:ℚ) (9920532593147,9920532593151) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (435337/8388608:ℚ) (91947141886,91947141892) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (2925705/8388608:ℚ) (1883406473088,1883406473112) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (5069687/8388608:ℚ) (4501474844571,4501474844598) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw445,pw440,![pw450,pw451,pw452,pw453]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw140.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw115.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100100001100 : Fin 3 → ℚ := ![(226243/524288:ℚ), (105877/262144:ℚ), (-12450289/16777216:ℚ)]

private def mixed_1100100001100 : ℚ := (-12459/8192:ℚ)

private def form_1100100001100 : CornerBilinear := cornerBilinearOf 2 shift_1100100001100 mixed_1100100001100

private theorem check_1100100001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100001100) (cross:=mixed_1100100001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100001100) (ps:=profiles) box_1100100001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt99 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw92,pw113,pw47] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1100100001101 : RayRectangle := box_110010000110.half true true

private theorem check_1100100001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100001101 :=
  adaptiveCornerCheck_omitted (r:=box_1100100001101) (main:=2) ![⟨(1709780940572,1709780940595),
    (5064145854069,5064145854135),
    (5354505562457,5354505562521)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4653920894091,4653920894118),
    (7371682281898,7371682281942),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110010000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010000110 :=
  adaptiveCornerCheck_split box_110010000110 true check_1100100001100 check_1100100001101

private def box_110010000111 : RayRectangle := box_11001000011.half false true

private theorem check_110010000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010000111 :=
  adaptiveCornerCheck_omitted (r:=box_110010000111) (main:=2) ![⟨(1974967839573,1974967839597),
    (5354505562457,5354505562521),
    (5634096291049,5634096291111)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001000011 :=
  adaptiveCornerCheck_split box_11001000011 false check_110010000110 check_110010000111

private theorem check_1100100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100001 :=
  adaptiveCornerCheck_split box_1100100001 false check_11001000010 check_11001000011

private theorem check_110010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010000 :=
  adaptiveCornerCheck_split box_110010000 true check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half false true

private theorem check_110010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010001 :=
  adaptiveCornerCheck_omitted (r:=box_110010001) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def box_1100100100 : RayRectangle := box_110010010.half false false

private def box_11001001000 : RayRectangle := box_1100100100.half true false

private def box_110010010000 : RayRectangle := box_11001001000.half false false

private def pw454 := cornerPower qLo qHi (32959261/33554432:ℚ) (9720329707425,9720329707430) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (2692323/33554432:ℚ) (183433671002,183433671010) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (10032355/33554432:ℚ) (1475467566887,1475467566909) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (21424925/33554432:ℚ) (4911349435462,4911349435488) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw398,pw57,![pw454,pw455,pw456,pw457]⟩

private def pw458 := cornerPower qLo qHi (33466321/33554432:ℚ) (9958412249543,9958412249546) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (3233839/33554432:ℚ) (245260820736,245260820745) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (9525295/33554432:ℚ) (1359030639764,1359030639786) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (20883409/33554432:ℚ) (4716060355752,4716060355779) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw398,pw266,![pw458,pw459,pw460,pw461]⟩

private def shift_110010010000 : Fin 3 → ℚ := ![(45201/131072:ℚ), (95185/262144:ℚ), (-12076569/16777216:ℚ)]

private def mixed_110010010000 : ℚ := (-9619/8192:ℚ)

private def form_110010010000 : CornerBilinear := cornerBilinearOf 2 shift_110010010000 mixed_110010010000

private theorem check_110010010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010010000) (cross:=mixed_110010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010010000) (ps:=profiles) box_110010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt60 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw46,pw140,pw15] (by decide +kernel) (gx:=gap41Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_110010010001 : RayRectangle := box_11001001000.half false true

private def box_1100100100010 : RayRectangle := box_110010010001.half true false

private def box_11001001000100 : RayRectangle := box_1100100100010.half false false

private def pw462 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (33215717/33554432:ℚ) (9840479097540,9840479097544) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (2960155/33554432:ℚ) (213186337801,213186337809) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (9775899/33554432:ℚ) (1416135745412,1416135745434) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (21157093/33554432:ℚ) (4814394617996,4814394618023) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw398,pw462,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower qLo qHi (19/64:ℚ) (1458978784957,1458978784979) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (16571929/16777216:ℚ) (9806758302853,9806758302857) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (1253863/16777216:ℚ) (163903261151,163903261159) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (5186023/16777216:ℚ) (1555430713786,1555430713808) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (10542617/16777216:ℚ) (4788503309120,4788503309147) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw467,pw57,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (33405419/33554432:ℚ) (9929704351263,9929704351267) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (2770453/33554432:ℚ) (191942009910,191942009918) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (10110485/33554432:ℚ) (1493721255446,1493721255468) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (20822507/33554432:ℚ) (4694280361361,4694280361388) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw467,pw462,![pw472,pw473,pw474,pw475]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (9/32:ℚ) (19/64:ℚ) pw212.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((9/32:ℚ):ℝ) ((19/64:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw212 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw92.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11001001000100 : Fin 3 → ℚ := ![(97967/262144:ℚ), (48789/131072:ℚ), (-12201035/16777216:ℚ)]

private def mixed_11001001000100 : ℚ := (-5105/4096:ℚ)

private def form_11001001000100 : CornerBilinear := cornerBilinearOf 2 shift_11001001000100 mixed_11001001000100

private theorem check_11001001000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001001000100) (cross:=mixed_11001001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001001000100) (ps:=profiles) box_11001001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt104 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw82,pw140,pw47] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_11001001000101 : RayRectangle := box_1100100100010.half false true

private theorem check_11001001000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001001000101 :=
  adaptiveCornerCheck_omitted (r:=box_11001001000101) (main:=2) ![⟨(1520298809160,1520298809182),
    (4914454854596,4914454854663),
    (5064145854069,5064145854135)⟩,⟨(148795504765,148795504772),
    (1975308641971,1975308642033),
    (2250731490695,2250731490759)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (7484547983565,7484547983607),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100100100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100100010 :=
  adaptiveCornerCheck_split box_1100100100010 false check_11001001000100 check_11001001000101

private def box_1100100100011 : RayRectangle := box_110010010001.half true true

private theorem check_1100100100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100100011 :=
  adaptiveCornerCheck_omitted (r:=box_1100100100011) (main:=2) ![⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4653920894091,4653920894118),
    (7371682281898,7371682281942),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110010010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010010001 :=
  adaptiveCornerCheck_split box_110010010001 true check_1100100100010 check_1100100100011

private theorem check_11001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001001000 :=
  adaptiveCornerCheck_split box_11001001000 false check_110010010000 check_110010010001

private def box_11001001001 : RayRectangle := box_1100100100.half true true

private def box_110010010010 : RayRectangle := box_11001001001.half false false

private def box_1100100100100 : RayRectangle := box_110010010010.half true false

private def box_11001001001000 : RayRectangle := box_1100100100100.half false false

private def pw476 := cornerPower qLo qHi (17/64:ℚ) (1223172958066,1223172958086) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (8316929/8388608:ℚ) (9864906954034,9864906954038) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (858111/8388608:ℚ) (269559744756,269559744766) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (2299903/8388608:ℚ) (1286122010384,1286122010405) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (5302273/8388608:ℚ) (4833162343664,4833162343690) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw476,pw266,![pw477,pw478,pw479,pw480]⟩

private def pw481 := cornerPower qLo qHi (33508217/33554432:ℚ) (9978178879974,9978178879977) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (3716231/33554432:ℚ) (305727876789,305727876799) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (8959111/33554432:ℚ) (1233240620578,1233240620598) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (20925305/33554432:ℚ) (4731064948042,4731064948068) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw476,pw284,![pw481,pw482,pw483,pw484]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (17/64:ℚ) pw44.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((17/64:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11001001001000 : Fin 3 → ℚ := ![(86461/262144:ℚ), (3059/8192:ℚ), (-12060883/16777216:ℚ)]

private def mixed_11001001001000 : ℚ := (-4485/4096:ℚ)

private def form_11001001001000 : CornerBilinear := cornerBilinearOf 2 shift_11001001001000 mixed_11001001001000

private theorem check_11001001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001001001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001001001000) (cross:=mixed_11001001001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001001001000) (ps:=profiles) box_11001001001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt64 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw46,pw212,pw47] (by decide +kernel) (gx:=gap49Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_11001001001001 : RayRectangle := box_1100100100100.half false true

private theorem check_11001001001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001001001001 :=
  adaptiveCornerCheck_omitted (r:=box_11001001001001) (main:=2) ![⟨(1280681587941,1280681587962),
    (4604886430369,4604886430437),
    (4761456152524,4761456152591)⟩,⟨(266507636803,266507636813),
    (2504042796019,2504042796085),
    (2740331535159,2740331535227)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (7484547983565,7484547983607),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100100100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100100100 :=
  adaptiveCornerCheck_split box_1100100100100 false check_11001001001000 check_11001001001001

private def box_1100100100101 : RayRectangle := box_110010010010.half true true

private theorem check_1100100100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100100101 :=
  adaptiveCornerCheck_omitted (r:=box_1100100100101) (main:=2) ![⟨(1223172958066,1223172958086),
    (4444444444440,4444444444509),
    (4761456152524,4761456152591)⟩,⟨(334358031722,334358031733),
    (2740331535159,2740331535227),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4653920894091,4653920894118),
    (7371682281898,7371682281942),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110010010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010010010 :=
  adaptiveCornerCheck_split box_110010010010 true check_1100100100100 check_1100100100101

private def box_110010010011 : RayRectangle := box_11001001001.half false true

private theorem check_110010010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010010011 :=
  adaptiveCornerCheck_omitted (r:=box_110010010011) (main:=2) ![⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11001001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001001001 :=
  adaptiveCornerCheck_split box_11001001001 false check_110010010010 check_110010010011

private theorem check_1100100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100100 :=
  adaptiveCornerCheck_split box_1100100100 true check_11001001000 check_11001001001

private def box_1100100101 : RayRectangle := box_110010010.half false true

private theorem check_1100100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100101 :=
  adaptiveCornerCheck_omitted (r:=box_1100100101) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010010 :=
  adaptiveCornerCheck_split box_110010010 false check_1100100100 check_1100100101

private def box_110010011 : RayRectangle := box_11001001.half false true

private theorem check_110010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010011 :=
  adaptiveCornerCheck_omitted (r:=box_110010011) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (5634096291049,5634096291111),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half true true

private theorem check_1100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_omitted (r:=box_1100101) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private theorem check_110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_omitted (r:=box_110011) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 true check_110010 check_110011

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

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_omitted (r:=box_11100) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_11101 : RayRectangle := box_1110.half true true

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_omitted (r:=box_11101) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def pw485 := cornerPower qLo qHi (38545757/33554432:ℚ) (12458249993218,12458249993239) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (11785891/33554432:ℚ) (1904639983730,1904639983754) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (4991325/33554432:ℚ) (487966013109,487966013122) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw485,pw486,pw486,pw487]⟩

private def pw488 := cornerPower qLo qHi (44129815/33554432:ℚ) (15437691195395,15437691195443) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (22979049/33554432:ℚ) (5487870929506,5487870929531) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (6201833/33554432:ℚ) (688427522426,688427522441) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw488,pw489,pw490,pw490]⟩

private def pt111 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw488,pw490,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (51394343/33554432:ℚ) (19655326312692,19655326312785) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (15714521/33554432:ℚ) (3004942007543,3004942007570) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw491,pw492,pw492,pw492]⟩

private def pw493 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def shift_1111 : Fin 3 → ℚ := ![(1121255/2097152:ℚ), (1121255/2097152:ℚ), (-12280895/16777216:ℚ)]

private def mixed_1111 : ℚ := (-840235/2097152:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 2 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt110 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw493,pw15,pw15,pw104] (by decide +kernel) (gx:=gap17Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)], ![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)], ![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)], ![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)], ![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)], ![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)], ![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)], ![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)], ![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]]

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


end HlawkaExplicitZeroBox101Ray2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)], ![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)], ![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)], ![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)], ![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)], ![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)], ![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)], ![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)], ![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitZeroBox101Ray2.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

