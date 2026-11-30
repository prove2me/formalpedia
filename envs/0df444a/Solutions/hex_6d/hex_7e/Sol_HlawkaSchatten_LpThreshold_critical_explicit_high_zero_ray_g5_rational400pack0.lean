-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g5_rational400pack0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:58:12.733694+00:00
-- url     : https://prove2.me/submissions/7851e652-f6d2-4f39-8f3d-ed35e2394a45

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
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 16000
set_option maxHeartbeats 45000000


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
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG5RationalPack400Bin0P0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)]⟩,
  ⟨![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)]⟩,
  ⟨![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)],![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)],![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)],![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)],![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)]⟩,
  ⟨![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)]⟩,
  ⟨![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)],![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]⟩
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

private def box_00 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(-1:ℚ),(0:ℚ)⟩⟩

private def box_000 : RayRectangle := box_00.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (6630363/16777216:ℚ) (2295993814913,2295993814939) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (10146853/16777216:ℚ) (4506738650690,4506738650717) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (23407579/16777216:ℚ) (16952883992317,16952883992381) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1405761/2097152:ℚ) (5304724345005,5304724345031) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (691391/2097152:ℚ) (1722648874431,1722648874455) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (357185/2097152:ℚ) (604757360722,604757360736) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (2454337/2097152:ℚ) (12830977143968,12830977143993) (by decide +kernel)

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

private def shift_000 : Fin 3 → ℚ := ![(-421421/4194304:ℚ), (668939/16777216:ℚ), (-7473205/8388608:ℚ)]

private def mixed_000 : ℚ := (-1410773/8388608:ℚ)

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

private def pw24 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (5961271/8388608:ℚ) (5819278908392,5819278908417) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (1766967/8388608:ℚ) (846903543866,846903543883) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (2427337/8388608:ℚ) (1400886254451,1400886254472) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (10155575/8388608:ℚ) (13538640485226,13538640485256) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(1910825/8388608:ℚ), (485811/8388608:ℚ), (-14970665/16777216:ℚ)]

private def mixed_0010 : ℚ := (208729/1048576:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw16,pw32,pw33] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw34 := cornerPower qLo qHi (19901517/33554432:ℚ) (4369477701510,4369477701537) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (3124301/33554432:ℚ) (232224683130,232224683139) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (5264307/33554432:ℚ) (530936278726,530936278740) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (45067341/33554432:ℚ) (15960731252422,15960731252475) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (13707999/16777216:ℚ) (7259824914159,7259824914178) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (3069217/16777216:ℚ) (677306691083,677306691098) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1125087/16777216:ℚ) (138036185845,138036185852) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (17902303/16777216:ℚ) (11083540682826,11083540682836) (by decide +kernel)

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

private def shift_00110 : Fin 3 → ℚ := ![(-364759/2097152:ℚ), (-680563/8388608:ℚ), (-3890651/4194304:ℚ)]

private def mixed_00110 : ℚ := (-777345/1048576:ℚ)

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

private def pw51 := cornerPower qLo qHi (28073665/33554432:ℚ) (7537779353803,7537779353820) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (2907841/33554432:ℚ) (207245801957,207245801965) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (5480767/33554432:ℚ) (565951810517,565951810531) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (36462273/33554432:ℚ) (11407944342668,11407944342681) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(1673213/4194304:ℚ), (-34277/4194304:ℚ), (-7762515/8388608:ℚ)]

private def mixed_001110 : ℚ := (355619/524288:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw55,pw56,pw57] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw58 := cornerPower qLo qHi (26248807/33554432:ℚ) (6776088798229,6776088798250) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (1082983/33554432:ℚ) (43312937273,43312937277) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (3111321/33554432:ℚ) (230697395447,230697395456) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (38831719/33554432:ℚ) (12605057461781,12605057461803) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (30074411/33554432:ℚ) (8406798864912,8406798864925) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (3480021/33554432:ℚ) (275505696463,275505696473) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (714283/33554432:ℚ) (22394097450,22394097454) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (34268715/33554432:ℚ) (10339490129239,10339490129244) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw62,pw63,pw64,pw65]⟩

private def pw66 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw67.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-561261/2097152:ℚ), (-441121/2097152:ℚ), (-1994451/2097152:ℚ)]

private def mixed_0011110 : ℚ := (-625471/262144:ℚ)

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

private def pw74 := cornerPower qLo qHi (30372149/33554432:ℚ) (8539093060332,8539093060344) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (1012021/33554432:ℚ) (38901723075,38901723079) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (3182283/33554432:ℚ) (239092404724,239092404733) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (34566453/33554432:ℚ) (10482233339785,10482233339792) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw74,pw75,pw76,pw77]⟩

private def gap6Cap : ℚ := 4*(pw66.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw66 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(293481/524288:ℚ), (-50333/524288:ℚ), (-15893417/16777216:ℚ)]

private def mixed_00111110 : ℚ := (450815/262144:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw69,pw46,pw78] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw79 := cornerPower qLo qHi (924841/1048576:ℚ) (8195349809219,8195349809233) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (7337/1048576:ℚ) (3839518849,3839518853) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (58199/1048576:ℚ) (102279201272,102279201278) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (1121449/1048576:ℚ) (11123682774177,11123682774188) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw66,pw42,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (1972795/2097152:ℚ) (9076585315113,9076585315121) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (124357/2097152:ℚ) (113583416905,113583416912) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (6715/2097152:ℚ) (1112187669,1112187672) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (2103867/2097152:ℚ) (10050797396272,10050797396276) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw66,pw3,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw88.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_001111110 : Fin 3 → ℚ := ![(-441733/1048576:ℚ), (-766159/2097152:ℚ), (-16277813/16777216:ℚ)]

private def mixed_001111110 : ℚ := (-893503/131072:ℚ)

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

private def pw94 := cornerPower qLo qHi (7917739/8388608:ℚ) (9125051447198,9125051447207) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (53419/8388608:ℚ) (3306980437,3306980441) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (470869/8388608:ℚ) (104122615586,104122615592) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (8442027/8388608:ℚ) (10101118884640,10101118884644) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw66,![pw94,pw95,pw96,pw97]⟩

private def gap8Cap : ℚ := 4*(pw87.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw87 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_0011111110 : Fin 3 → ℚ := ![(637893/1048576:ℚ), (-250231/1048576:ℚ), (-16192547/16777216:ℚ)]

private def mixed_0011111110 : ℚ := (183277/65536:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 2 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt14 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw98,pw67,pw99] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def pw100 := cornerPower qLo qHi (16578105/16777216:ℚ) (9812551602877,9812551602882) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (199111/16777216:ℚ) (8870684870,8870684873) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw100,pw101,pw101,pw100]⟩

private def pw102 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_0011111111 : Fin 3 → ℚ := ![(-271457/524288:ℚ), (-218339/524288:ℚ), (-8189497/8388608:ℚ)]

private def mixed_0011111111 : ℚ := (-498765/32768:ℚ)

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

def weights : Fin 12 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)], ![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)], ![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)], ![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)], ![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_00.horizontal.Contains x := hx
  have hY : box_00.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_00 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG5RationalPack400Bin0P0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG5RationalPack400Bin0P1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)]⟩,
  ⟨![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)]⟩,
  ⟨![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)],![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)],![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)],![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)],![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)]⟩,
  ⟨![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)]⟩,
  ⟨![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)],![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]⟩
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

private def box_011 : RayRectangle := ⟨⟨(-1/2:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw0 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1405761/2097152:ℚ) (5304724345005,5304724345031) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (691391/2097152:ℚ) (1722648874431,1722648874455) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (357185/2097152:ℚ) (604757360722,604757360736) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2454337/2097152:ℚ) (12830977143968,12830977143993) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (6461155/8388608:ℚ) (6611459818345,6611459818366) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (4024605/8388608:ℚ) (3122121787653,3122121787681) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2266851/8388608:ℚ) (1256950667407,1256950667427) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (8558307/8388608:ℚ) (10322524967525,10322524967530) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (13707999/16777216:ℚ) (7259824914159,7259824914178) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3069217/16777216:ℚ) (677306691083,677306691098) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (1125087/16777216:ℚ) (138036185845,138036185852) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (17902303/16777216:ℚ) (11083540682826,11083540682836) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw6,pw1,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (7730603/8388608:ℚ) (8785592009001,8785592009012) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (2755157/8388608:ℚ) (1712385761944,1712385761968) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (1439147/8388608:ℚ) (611754102302,611754102316) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw6,pw6,![pw15,pw16,pw17,pw15]⟩

private def pw18 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw19.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw18.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw18 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-364759/2097152:ℚ), (16685/131072:ℚ), (-3890651/4194304:ℚ)]

private def mixed_011000 : ℚ := (-76985/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw21,pw22,pw23] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private def pw24 := cornerPower qLo qHi (14819525/16777216:ℚ) (8214730597932,8214730597946) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (10346299/16777216:ℚ) (4647946302378,4647946302405) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (6430917/16777216:ℚ) (2187495332034,2187495332060) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw24,pw25,pw26,pw24]⟩

private def pw27 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (14105063/16777216:ℚ) (7595934537487,7595934537504) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (6866457/16777216:ℚ) (2426916593897,2426916593923) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (3619303/16777216:ℚ) (879557988417,879557988434) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (16202215/16777216:ℚ) (9462261420132,9462261420138) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw27,pw6,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower qLo qHi (31939577/33554432:ℚ) (9248023910084,9248023910092) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (18392071/33554432:ℚ) (3855988852909,3855988852937) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (10968057/33554432:ℚ) (1699457095204,1699457095227) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (27745273/33554432:ℚ) (7398506958708,7398506958726) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw37.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw19.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0110010 : Fin 3 → ℚ := ![(-333333/2097152:ℚ), (329895/2097152:ℚ), (-7497457/8388608:ℚ)]

private def mixed_0110010 : ℚ := (64979/524288:ℚ)

private def form_0110010 : CornerBilinear := cornerBilinearOf 2 shift_0110010 mixed_0110010

private theorem check_0110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110010) (cross:=mixed_0110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110010) (ps:=profiles) box_0110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw39,pw40,pw41] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0110011 : RayRectangle := box_011001.half false true

private def box_01100110 : RayRectangle := box_0110011.half true false

private def pw42 := cornerPower qLo qHi (7561195/8388608:ℚ) (8482405778434,8482405778447) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (3973141/8388608:ℚ) (3059081399489,3059081399517) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (2318315/8388608:ℚ) (1302479143543,1302479143564) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw27,pw27,![pw42,pw43,pw44,pw42]⟩

private def pw45 := cornerPower qLo qHi (32589229/33554432:ℚ) (9547932134807,9547932134813) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (13548115/33554432:ℚ) (2375358735116,2375358735142) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (7423405/33554432:ℚ) (915412819757,915412819775) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (28394925/33554432:ℚ) (7674952413423,7674952413440) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw6,pw27,![pw45,pw46,pw47,pw48]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw19.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw19.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_01100110 : Fin 3 → ℚ := ![(-168851/262144:ℚ), (1166009/2097152:ℚ), (-8853741/8388608:ℚ)]

private def mixed_01100110 : ℚ := (367837/262144:ℚ)

private def form_01100110 : CornerBilinear := cornerBilinearOf 2 shift_01100110 mixed_01100110

private theorem check_01100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100110) (cross:=mixed_01100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100110) (ps:=profiles) box_01100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw21,pw22,pw38] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_01100111 : RayRectangle := box_0110011.half true true

private def box_011001110 : RayRectangle := box_01100111.half false false

private def pw50 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (15706255/16777216:ℚ) (9007311458955,9007311458964) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (7362417/16777216:ℚ) (2710564406549,2710564406576) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (4171919/16777216:ℚ) (1101726965831,1101726965850) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (14657679/16777216:ℚ) (8072991900490,8072991900505) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw50,pw27,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (33100111/33554432:ℚ) (9786250366657,9786250366662) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (17231537/33554432:ℚ) (3477529652590,3477529652618) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (10031439/33554432:ℚ) (1475254051271,1475254051293) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (26808655/33554432:ℚ) (7006578514054,7006578514074) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw50,pw0,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw60.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw37.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_011001110 : Fin 3 → ℚ := ![(-70371/524288:ℚ), (445531/2097152:ℚ), (-15519081/16777216:ℚ)]

private def mixed_011001110 : ℚ := (1799/32768:ℚ)

private def form_011001110 : CornerBilinear := cornerBilinearOf 2 shift_011001110 mixed_011001110

private theorem check_011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001110) (cross:=mixed_011001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001110) (ps:=profiles) box_011001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw61,pw62,pw63] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_011001111 : RayRectangle := box_01100111.half false true

private theorem check_011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011001111) (main:=2) ![(14263/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw64 := cornerPower qLo qHi (28993109/33554432:ℚ) (7932791518653,7932791518669) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (8755627/33554432:ℚ) (1189141662988,1189141663008) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (3827285/33554432:ℚ) (320334490355,320334490366) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (33187413/33554432:ℚ) (9827191968501,9827191968505) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw6,pw18,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (30074411/33554432:ℚ) (8406798864912,8406798864925) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (3480021/33554432:ℚ) (275505696463,275505696473) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (714283/33554432:ℚ) (22394097450,22394097454) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (34268715/33554432:ℚ) (10339490129239,10339490129244) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw18,pw1,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (31745713/33554432:ℚ) (9159213552929,9159213552938) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (6003023/33554432:ℚ) (653778914340,653778914355) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (2385585/33554432:ℚ) (151431905068,151431905075) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw18,pw18,![pw72,pw73,pw74,pw72]⟩

private def pw75 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw75.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := 4*(pw36.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw36 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_01101000 : Fin 3 → ℚ := ![(-561261/2097152:ℚ), (331659/2097152:ℚ), (-1994451/2097152:ℚ)]

private def mixed_01101000 : ℚ := (-94191/262144:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw22,pw75,pw76] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def box_011010010 : RayRectangle := box_01101001.half false false

private def pw77 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (30482419/33554432:ℚ) (8588282660048,8588282660060) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (7266317/33554432:ℚ) (884900758337,884900758354) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (3219443/33554432:ℚ) (243532579235,243532579245) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (32579571/33554432:ℚ) (9543447740600,9543447740606) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw77,pw18,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (2007733/2097152:ℚ) (9332677235390,9332677235397) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (613707/2097152:ℚ) (1426116200473,1426116200495) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (303797/2097152:ℚ) (467889043142,467889043155) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (1876661/2097152:ℚ) (8385615440490,8385615440502) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw77,pw6,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw86.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw75.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010010 : Fin 3 → ℚ := ![(-91091/131072:ℚ), (1319825/2097152:ℚ), (-8697903/8388608:ℚ)]

private def mixed_011010010 : ℚ := (143997/65536:ℚ)

private def form_011010010 : CornerBilinear := cornerBilinearOf 2 shift_011010010 mixed_011010010

private theorem check_011010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010010) (cross:=mixed_011010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010010) (ps:=profiles) box_011010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt3 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw62,pw86,pw49] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_011010011 : RayRectangle := box_01101001.half false true

private def box_0110100110 : RayRectangle := box_011010011.half true false

private def pw87 := cornerPower qLo qHi (31306647/33554432:ℚ) (8959246647959,8959246647969) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (8539241/33554432:ℚ) (1142900052844,1142900052864) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (4043671/33554432:ℚ) (349510757190,349510757200) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw77,pw77,![pw87,pw88,pw89,pw87]⟩

private def pw90 := cornerPower qLo qHi (32536457/33554432:ℚ) (9523438569923,9523438569930) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (7309431/33554432:ℚ) (893236993262,893236993279) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (3176329/33554432:ℚ) (238383778829,238383778838) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (30439305/33554432:ℚ) (8569037812380,8569037812391) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw18,pw77,![pw90,pw91,pw92,pw93]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw75.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw75.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100110 : Fin 3 → ℚ := ![(-140843/524288:ℚ), (5075/16384:ℚ), (-16047533/16777216:ℚ)]

private def mixed_0110100110 : ℚ := (8371/16384:ℚ)

private def form_0110100110 : CornerBilinear := cornerBilinearOf 2 shift_0110100110 mixed_0110100110

private theorem check_0110100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100110) (cross:=mixed_0110100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100110) (ps:=profiles) box_0110100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt13 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw22,pw75,pw49] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0110100111 : RayRectangle := box_011010011.half true true

private def pw94 := cornerPower qLo qHi (1041889/1048576:ℚ) (9899112148410,9899112148413) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (268831/1048576:ℚ) (1156368013039,1156368013059) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (124385/1048576:ℚ) (340871861358,340871861369) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (910817/1048576:ℚ) (7999259191766,7999259191781) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw18,pw6,![pw94,pw95,pw96,pw97]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw86.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw86 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_0110100111 : Fin 3 → ℚ := ![(-27563/131072:ℚ), (270765/1048576:ℚ), (-3971357/4194304:ℚ)]

private def mixed_0110100111 : ℚ := (6545/32768:ℚ)

private def form_0110100111 : CornerBilinear := cornerBilinearOf 2 shift_0110100111 mixed_0110100111

private theorem check_0110100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100111) (cross:=mixed_0110100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100111) (ps:=profiles) box_0110100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt15 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw60,pw98,pw20] (by decide +kernel) (gx:=gap12Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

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

private def pw99 := cornerPower qLo qHi (30774189/33554432:ℚ) (8718938570683,8718938570694) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (4877395/33554432:ℚ) (470430744461,470430744473) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (1414061/33554432:ℚ) (66104344485,66104344490) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (32871341/33554432:ℚ) (9679264775644,9679264775649) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw18,pw36,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (1972795/2097152:ℚ) (9076585315113,9076585315121) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (124357/2097152:ℚ) (113583416905,113583416912) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (6715/2097152:ℚ) (1112187669,1112187672) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (2103867/2097152:ℚ) (10050797396272,10050797396276) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw36,pw1,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (16149667/16777216:ℚ) (9413667337826,9413667337833) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1676125/16777216:ℚ) (259646294925,259646294934) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (421027/16777216:ℚ) (29067671669,29067671673) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw36,pw36,![pw107,pw108,pw109,pw107]⟩

private def pw110 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw110.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw59.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw59 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101000 : Fin 3 → ℚ := ![(-441733/1048576:ℚ), (139563/524288:ℚ), (-16277813/16777216:ℚ)]

private def mixed_0110101000 : ℚ := (-8709/16384:ℚ)

private def form_0110101000 : CornerBilinear := cornerBilinearOf 2 shift_0110101000 mixed_0110101000

private theorem check_0110101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101000) (cross:=mixed_0110101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101000) (ps:=profiles) box_0110101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw98,pw110,pw41] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0110101001 : RayRectangle := box_011010100.half true true

private def pw111 := cornerPower qLo qHi (33026315/33554432:ℚ) (9751691832668,9751691832673) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (4722421/33554432:ℚ) (446960770968,446960770980) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1569035/33554432:ℚ) (77949623339,77949623344) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (30929163/33554432:ℚ) (8788632281413,8788632281424) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw36,pw18,![pw111,pw112,pw113,pw114]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw110.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_0110101001 : Fin 3 → ℚ := ![(-90139/131072:ℚ), (283069/524288:ℚ), (-16564825/16777216:ℚ)]

private def mixed_0110101001 : ℚ := (244543/65536:ℚ)

private def form_0110101001 : CornerBilinear := cornerBilinearOf 2 shift_0110101001 mixed_0110101001

private theorem check_0110101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101001) (cross:=mixed_0110101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101001) (ps:=profiles) box_0110101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt13 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw86,pw115,pw49] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_split box_011010100 true check_0110101000 check_0110101001

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def box_011010101000 : RayRectangle := box_01101010100.half true false

private def pw116 := cornerPower qLo qHi (31885595/33554432:ℚ) (9223262637700,9223262637708) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (2717413/33554432:ℚ) (186150436545,186150436553) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (428315/33554432:ℚ) (9956398028,9956398032) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (32934171/33554432:ℚ) (9708604339823,9708604339828) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw36,pw59,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (8116837/8388608:ℚ) (9491397488952,9491397488958) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (271771/8388608:ℚ) (43573183982,43573183986) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (9627/8388608:ℚ) (218723250,218723253) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (8378981/8388608:ℚ) (9981816635678,9981816635681) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw59,pw1,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (510879/524288:ℚ) (9597678843301,9597678843306) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (29793/524288:ℚ) (106169421091,106169421097) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (2975/524288:ℚ) (2754499858,2754499862) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw59,pw59,![pw124,pw125,pw126,pw124]⟩

private def pw127 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw128 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw128.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := 4*(pw127.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw127 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101000 : Fin 3 → ℚ := ![(-94585/131072:ℚ), (387347/524288:ℚ), (-2074095/2097152:ℚ)]

private def mixed_011010101000 : ℚ := (91967/16384:ℚ)

private def form_011010101000 : CornerBilinear := cornerBilinearOf 2 shift_011010101000 mixed_011010101000

private theorem check_011010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101000) (cross:=mixed_011010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101000) (ps:=profiles) box_011010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw115,pw128,pw41] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_011010101001 : RayRectangle := box_01101010100.half true true

private def pw129 := cornerPower qLo qHi (32994745/33554432:ℚ) (9736921442479,9736921442483) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (2656839/33554432:ℚ) (179616663442,179616663450) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (488889/33554432:ℚ) (12278733173,12278733176) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (31946169/33554432:ℚ) (9251049305807,9251049305815) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw59,pw36,![pw129,pw130,pw131,pw132]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw128.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw128 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101001 : Fin 3 → ℚ := ![(-401623/524288:ℚ), (341049/524288:ℚ), (-8273231/8388608:ℚ)]

private def mixed_011010101001 : ℚ := (57625/8192:ℚ)

private def form_011010101001 : CornerBilinear := cornerBilinearOf 2 shift_011010101001 mixed_011010101001

private theorem check_011010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101001) (cross:=mixed_011010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101001) (ps:=profiles) box_011010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt21 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw75,pw128,pw49] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_split box_01101010100 true check_011010101000 check_011010101001

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def box_0110101010100 : RayRectangle := box_011010101010.half false false

private def pw133 := cornerPower qLo qHi (8212231/8388608:ℚ) (9668804700845,9668804700850) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (176377/8388608:ℚ) (21959623843,21959623847) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (45305/8388608:ℚ) (2546995412,2546995415) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (8343303/8388608:ℚ) (9914535029633,9914535029636) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw127,pw1,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (16547573/16777216:ℚ) (9783923850557,9783923850562) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (753931/16777216:ℚ) (73188033549,73188033554) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (32501/16777216:ℚ) (501507000,501507003) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (16285429/16777216:ℚ) (9539402795136,9539402795142) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw127,pw59,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw142 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw142.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010100 : Fin 3 → ℚ := ![(-14929/32768:ℚ), (16297/32768:ℚ), (-4113321/4194304:ℚ)]

private def mixed_0110101010100 : ℚ := (-8657/4096:ℚ)

private def form_0110101010100 : CornerBilinear := cornerBilinearOf 2 shift_0110101010100 mixed_0110101010100

private theorem check_0110101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010100) (cross:=mixed_0110101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010100) (ps:=profiles) box_0110101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw110,pw128,pw49] (by decide +kernel) (gx:=gap21Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_0110101010101 : RayRectangle := box_011010101010.half false true

private def box_01101010101010 : RayRectangle := box_0110101010101.half true false

private def box_011010101010100 : RayRectangle := box_01101010101010.half false false

private def pw143 := cornerPower qLo qHi (33029147/33554432:ℚ) (9753017220509,9753017220514) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (1049573/33554432:ℚ) (41214297219,41214297223) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (997/33554432:ℚ) (668016,668019) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw127,pw127,![pw143,pw144,pw145,pw143]⟩

private def pw146 := cornerPower qLo qHi (33011329/33554432:ℚ) (9744679428743,9744679428748) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (543103/33554432:ℚ) (14505806096,14505806100) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (280959/33554432:ℚ) (5103444369,5103444372) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (33273473/33554432:ℚ) (9867612825789,9867612825792) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw141,pw1,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (4156921/4194304:ℚ) (9859104142466,9859104142470) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (102919/4194304:ℚ) (28051099603,28051099607) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (4615/4194304:ℚ) (204600713,204600716) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (4124153/4194304:ℚ) (9736210033667,9736210033672) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw141,pw127,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw155 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw155.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := 4*(pw141.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw141 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010100 : Fin 3 → ℚ := ![(-31333/131072:ℚ), (-45711/262144:ℚ), (-8198259/8388608:ℚ)]

private def mixed_011010101010100 : ℚ := (-7977/256:ℚ)

private def form_011010101010100 : CornerBilinear := cornerBilinearOf 2 shift_011010101010100 mixed_011010101010100

private theorem check_011010101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010100) (cross:=mixed_011010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010100) (ps:=profiles) box_011010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw110,pw128,pw49] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_011010101010101 : RayRectangle := box_01101010101010.half false true

private def box_0110101010101010 : RayRectangle := box_011010101010101.half true false

private def pw156 := cornerPower qLo qHi (2069315/2097152:ℚ) (9790434860657,9790434860661) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (44221/2097152:ℚ) (22059756267,22059756271) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (11453/2097152:ℚ) (2592319175,2592319178) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw141,pw141,![pw156,pw157,pw158,pw156]⟩

private def pw159 := cornerPower qLo qHi (16578105/16777216:ℚ) (9812551602877,9812551602882) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (199111/16777216:ℚ) (8870684870,8870684873) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw1,pw1,![pw159,pw160,pw160,pw159]⟩

private def pw161 := cornerPower qLo qHi (33360009/33554432:ℚ) (9908318962430,9908318962434) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (456567/33554432:ℚ) (11017195748,11017195751) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (194423/33554432:ℚ) (2847313696,2847313699) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33097865/33554432:ℚ) (9785197903271,9785197903275) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw1,pw141,![pw161,pw162,pw163,pw164]⟩

private def gap24Cap : ℚ := 4*(pw154.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw154 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := 4*(pw154.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw154 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010101010 : Fin 3 → ℚ := ![(-13809/131072:ℚ), (-72727/131072:ℚ), (-8189497/8388608:ℚ)]

private def mixed_0110101010101010 : ℚ := (-13261/128:ℚ)

private def form_0110101010101010 : CornerBilinear := cornerBilinearOf 2 shift_0110101010101010 mixed_0110101010101010

private theorem check_0110101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010101010) (cross:=mixed_0110101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010101010) (ps:=profiles) box_0110101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw128,pw128,pw49] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_0110101010101011 : RayRectangle := box_011010101010101.half true true

private def pw165 := cornerPower qLo qHi (16724963/16777216:ℚ) (9950680989087,9950680989090) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (314397/16777216:ℚ) (18297299151,18297299155) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (52253/16777216:ℚ) (1064435277,1064435280) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (16462819/16777216:ℚ) (9704617783629,9704617783634) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw1,pw127,![pw165,pw166,pw167,pw168]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw155.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw155 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010101011 : Fin 3 → ℚ := ![(-44077/32768:ℚ), (41155/131072:ℚ), (-4123219/4194304:ℚ)]

private def mixed_0110101010101011 : ℚ := (56411/1024:ℚ)

private def form_0110101010101011 : CornerBilinear := cornerBilinearOf 2 shift_0110101010101011 mixed_0110101010101011

private theorem check_0110101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010101011) (cross:=mixed_0110101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010101011) (ps:=profiles) box_0110101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt31 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw128,pw128,pw49] (by decide +kernel) (gx:=gap24Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_011010101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010101 :=
  adaptiveCornerCheck_split box_011010101010101 true check_0110101010101010 check_0110101010101011

private theorem check_01101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101010 :=
  adaptiveCornerCheck_split box_01101010101010 false check_011010101010100 check_011010101010101

private def box_01101010101011 : RayRectangle := box_0110101010101.half true true

private def box_011010101010110 : RayRectangle := box_01101010101011.half false false

private def pw169 := cornerPower qLo qHi (8327823/8388608:ℚ) (9885395101055,9885395101059) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (322929/8388608:ℚ) (57271587913,57271587918) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (4751/8388608:ℚ) (71413041,71413044) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (8131215/8388608:ℚ) (9518059057752,9518059057758) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw141,pw59,![pw169,pw170,pw171,pw172]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw142.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010110 : Fin 3 → ℚ := ![(-13153/16384:ℚ), (216295/262144:ℚ), (-4164631/4194304:ℚ)]

private def mixed_011010101010110 : ℚ := (10075/2048:ℚ)

private def form_011010101010110 : CornerBilinear := cornerBilinearOf 2 shift_011010101010110 mixed_011010101010110

private theorem check_011010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010110) (cross:=mixed_011010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010110) (ps:=profiles) box_011010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt31 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw110,pw128,pw49] (by decide +kernel) (gx:=gap22Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_011010101010111 : RayRectangle := box_01101010101011.half false true

private def box_0110101010101110 : RayRectangle := box_011010101010111.half false false

private def pw173 := cornerPower qLo qHi (16677985/16777216:ℚ) (9906417659644,9906417659648) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (361375/16777216:ℚ) (22816291839,22816291843) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (33695/16777216:ℚ) (531020589,531020592) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (16481377/16777216:ℚ) (9721962513356,9721962513361) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw154,pw127,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (33427415/33554432:ℚ) (9940069265679,9940069265682) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (1175593/33554432:ℚ) (49328548123,49328548127) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (4055/33554432:ℚ) (6173035,6173038) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (32509911/33554432:ℚ) (9511126305140,9511126305147) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw154,pw59,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw182 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw182.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010101110 : Fin 3 → ℚ := ![(-19545/65536:ℚ), (87589/131072:ℚ), (-8296195/8388608:ℚ)]

private def mixed_0110101010101110 : ℚ := (-15521/1024:ℚ)

private def form_0110101010101110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010101110 mixed_0110101010101110

private theorem check_0110101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010101110) (cross:=mixed_0110101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010101110) (ps:=profiles) box_0110101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw110,pw128,pw49] (by decide +kernel) (gx:=gap28Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_0110101010101111 : RayRectangle := box_011010101010111.half false true

private def box_01101010101011110 : RayRectangle := box_0110101010101111.half true false

private def pw183 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (8352043/8388608:ℚ) (9931001396327,9931001396331) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (233173/8388608:ℚ) (34180617163,34180617167) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (3797/8388608:ℚ) (50059931,50059934) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (8188203/8388608:ℚ) (9624004879513,9624004879518) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw154,pw183,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (8378995/8388608:ℚ) (9981843069844,9981843069847) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (206221/8388608:ℚ) (28133870627,28133870631) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (9613/8388608:ℚ) (218219325,218219328) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (8182387/8388608:ℚ) (9613172586942,9613172586947) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw1,pw183,![pw188,pw189,pw190,pw191]⟩

private def gap29Cap : ℚ := 4*(pw181.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw181 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw142.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101011110 : Fin 3 → ℚ := ![(-179/16384:ℚ), (32509/65536:ℚ), (-8270301/8388608:ℚ)]

private def mixed_01101010101011110 : ℚ := (-3463/128:ℚ)

private def form_01101010101011110 : CornerBilinear := cornerBilinearOf 2 shift_01101010101011110 mixed_01101010101011110

private theorem check_01101010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101011110) (cross:=mixed_01101010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101011110) (ps:=profiles) box_01101010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt39 pt35 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw128,pw128,pw49] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_01101010101011111 : RayRectangle := box_0110101010101111.half true true

private theorem check_01101010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01101010101011111) (main:=2) ![(0:ℚ), (323/131072:ℚ), (1:ℚ)] ![(81/524288:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101111 :=
  adaptiveCornerCheck_split box_0110101010101111 true check_01101010101011110 check_01101010101011111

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

private def pw192 := cornerPower qLo qHi (33356733/33554432:ℚ) (9906776820911,9906776820914) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (2294851/33554432:ℚ) (142405243124,142405243131) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (326589/33554432:ℚ) (6478199560,6478199564) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (31783869/33554432:ℚ) (9176668058494,9176668058502) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw127,pw36,![pw192,pw193,pw194,pw195]⟩

private def shift_0110101010110 : Fin 3 → ℚ := ![(-10853/16384:ℚ), (299603/524288:ℚ), (-16492135/16777216:ℚ)]

private def mixed_0110101010110 : ℚ := (18451/4096:ℚ)

private def form_0110101010110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010110 mixed_0110101010110

private theorem check_0110101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010110) (cross:=mixed_0110101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010110) (ps:=profiles) box_0110101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt28 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw115,pw128,pw49] (by decide +kernel) (gx:=gap21Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_0110101010111 : RayRectangle := box_011010101011.half false true

private theorem check_0110101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0110101010111) (main:=2) ![(0:ℚ), (1/256:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_split box_011010101011 false check_0110101010110 check_0110101010111

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def box_011010101100 : RayRectangle := box_01101010110.half true false

private def pw196 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (32656509/33554432:ℚ) (9579193093674,9579193093679) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (4043651/33554432:ℚ) (349508017300,349508017311) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (1199229/33554432:ℚ) (50909700392,50909700396) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (31607933/33554432:ℚ) (9096288108015,9096288108024) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw36,pw196,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (16664805/16777216:ℚ) (9894012365888,9894012365891) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1685275/16777216:ℚ) (261896427763,261896427772) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (411877/16777216:ℚ) (28072810182,28072810186) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (15616229/16777216:ℚ) (8925619330101,8925619330110) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw59,pw196,![pw201,pw202,pw203,pw204]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw110.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101100 : Fin 3 → ℚ := ![(-215743/524288:ℚ), (211733/524288:ℚ), (-8143915/8388608:ℚ)]

private def mixed_011010101100 : ℚ := (11155/8192:ℚ)

private def form_011010101100 : CornerBilinear := cornerBilinearOf 2 shift_011010101100 mixed_011010101100

private theorem check_011010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101100) (cross:=mixed_011010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101100) (ps:=profiles) box_011010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt42 pt26 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw75,pw110,pw38] (by decide +kernel) (gx:=gap18Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_011010101101 : RayRectangle := box_01101010110.half true true

private theorem check_011010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011010101101) (main:=2) ![(1/256:ℚ), (11877/524288:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_split box_01101010110 true check_011010101100 check_011010101101

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private theorem check_01101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01101010111) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw205 := cornerPower qLo qHi (32380989/33554432:ℚ) (9451414816341,9451414816348) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (5367747/33554432:ℚ) (547566221950,547566221963) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (1972285/33554432:ℚ) (112010698346,112010698352) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (31332413/33554432:ℚ) (8970936404020,8970936404030) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw196,pw18,![pw205,pw206,pw207,pw208]⟩

private def pw209 := cornerPower qLo qHi (8289999/8388608:ℚ) (9814327554687,9814327554691) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (1671473/8388608:ℚ) (775515128405,775515128421) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (687823/8388608:ℚ) (189842218457,189842218466) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (7503567/8388608:ℚ) (8380168112361,8380168112374) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw196,pw77,![pw209,pw210,pw211,pw212]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw115.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw213 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_01101011000 : Fin 3 → ℚ := ![(-67231/262144:ℚ), (76195/262144:ℚ), (-16022009/16777216:ℚ)]

private def mixed_01101011000 : ℚ := (11737/32768:ℚ)

private def form_01101011000 : CornerBilinear := cornerBilinearOf 2 shift_01101011000 mixed_01101011000

private theorem check_01101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101011000) (cross:=mixed_01101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101011000) (ps:=profiles) box_01101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt17 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw213,pw75,pw38] (by decide +kernel) (gx:=gap32Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_01101011001 : RayRectangle := box_0110101100.half false true

private theorem check_01101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01101011001) (main:=2) ![(97/8192:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (74049/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_split box_0110101100 false check_01101011000 check_01101011001

private def box_0110101101 : RayRectangle := box_011010110.half true true

private theorem check_0110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0110101101) (main:=2) ![(97/8192:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_split box_011010110 true check_0110101100 check_0110101101

private def box_011010111 : RayRectangle := box_01101011.half false true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011010111) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw214 := cornerPower qLo qHi (7938493/8388608:ℚ) (9162990601772,9162990601781) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (3071555/8388608:ℚ) (2034373873827,2034373873852) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (1647037/8388608:ℚ) (757622454857,757622454873) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (7414205/8388608:ℚ) (8222538091022,8222538091035) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw6,pw50,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (16473669/16777216:ℚ) (9714757053017,9714757053022) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (5546427/16777216:ℚ) (1730207035783,1730207035807) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (2842181/16777216:ℚ) (599633481575,599633481589) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (14376517/16777216:ℚ) (7828932816502,7828932816518) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw77,pw50,![pw218,pw219,pw220,pw221]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw19.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110110000 : Fin 3 → ℚ := ![(-46135/262144:ℚ), (15551/65536:ℚ), (-3937855/4194304:ℚ)]

private def mixed_0110110000 : ℚ := (3975/32768:ℚ)

private def form_0110110000 : CornerBilinear := cornerBilinearOf 2 shift_0110110000 mixed_0110110000

private theorem check_0110110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110110000) (cross:=mixed_0110110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110110000) (ps:=profiles) box_0110110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt46 pt15 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw37,pw213,pw20] (by decide +kernel) (gx:=gap10Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_0110110001 : RayRectangle := box_011011000.half true true

private theorem check_0110110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0110110001) (main:=2) ![(72011/1048576:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_split box_011011000 true check_0110110000 check_0110110001

private def box_011011001 : RayRectangle := box_01101100.half false true

private theorem check_011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011011001) (main:=2) ![(4705/131072:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_split box_01101100 false check_011011000 check_011011001

private def box_01101101 : RayRectangle := box_0110110.half true true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01101101) (main:=2) ![(4705/131072:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 true check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half false true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0110111) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw222 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (31347667/33554432:ℚ) (8977859629893,8977859629903) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (23178285/33554432:ℚ) (5563477104413,5563477104438) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (14570451/33554432:ℚ) (2665659683376,2665659683403) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (27153363/33554432:ℚ) (7149905724730,7149905724749) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw222,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (15393019/16777216:ℚ) (8724259979128,8724259979139) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (9772805/16777216:ℚ) (4246276309450,4246276309478) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (5955835/16777216:ℚ) (1936956839209,1936956839233) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (14344443/16777216:ℚ) (7801267386038,7801267386054) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw227,pw0,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (16245285/16777216:ℚ) (9502159484088,9502159484094) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (11017691/16777216:ℚ) (5134987556289,5134987556315) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (6808101/16777216:ℚ) (2394307066683,2394307066709) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (13099557/16777216:ℚ) (6755767889598,6755767889619) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw227,pw222,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw236.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw236 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw21.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw237 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_011100000 : Fin 3 → ℚ := ![(-1793/16384:ℚ), (421215/2097152:ℚ), (-7666995/8388608:ℚ)]

private def mixed_011100000 : ℚ := (4085/131072:ℚ)

private def form_011100000 : CornerBilinear := cornerBilinearOf 2 shift_011100000 mixed_011100000

private theorem check_011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011100000) (cross:=mixed_011100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011100000) (ps:=profiles) box_011100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw237,pw236,pw63] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_011100001 : RayRectangle := box_01110000.half false true

private theorem check_011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011100001) (main:=2) ![(109149/524288:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(283237/1048576:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110000 :=
  adaptiveCornerCheck_split box_01110000 false check_011100000 check_011100001

private def box_01110001 : RayRectangle := box_0111000.half true true

private theorem check_01110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01110001) (main:=2) ![(109149/524288:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_split box_0111000 true check_01110000 check_01110001

private def box_0111001 : RayRectangle := box_011100.half false true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_0111001) (main:=2) ![(14263/131072:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 false check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half true true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_011101) (main:=2) ![(14263/131072:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 true check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half false true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_01111) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

def weights : Fin 12 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)], ![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)], ![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)], ![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)], ![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]]

theorem verified (x y : ℝ) (hx : ((-1/2:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_011.horizontal.Contains x := hx
  have hY : box_011.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_011 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG5RationalPack400Bin0P1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG5RationalPack400Bin0P2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)]⟩,
  ⟨![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)]⟩,
  ⟨![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)],![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)],![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)],![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)],![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)]⟩,
  ⟨![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)]⟩,
  ⟨![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)],![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]⟩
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

private def box_100 : RayRectangle := ⟨⟨(0:ℚ),(1/2:ℚ)⟩,⟨(-1:ℚ),(0:ℚ)⟩⟩

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw0 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw2,pw3,pw4]⟩

private def pw5 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (5961271/8388608:ℚ) (5819278908392,5819278908417) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (1766967/8388608:ℚ) (846903543866,846903543883) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (2427337/8388608:ℚ) (1400886254451,1400886254472) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (10155575/8388608:ℚ) (13538640485226,13538640485256) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw5,![pw6,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw10,pw1,![pw11,pw11,pw12,pw13]⟩

private def pw14 := cornerPower qLo qHi (6969249/8388608:ℚ) (7454256067362,7454256067380) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (2774945/8388608:ℚ) (1731919555381,1731919555404) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (3516511/8388608:ℚ) (2520885705847,2520885705873) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (9066401/8388608:ℚ) (11310572728420,11310572728432) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw10,pw5,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw18.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw18 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw19.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(57575/1048576:ℚ), (485811/8388608:ℚ), (-14970665/16777216:ℚ)]

private def mixed_10000 : ℚ := (16977/524288:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw21,pw22,pw23] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw24 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw5,pw1,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (16188923/16777216:ℚ) (9449960838599,9449960838605) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (7800315/16777216:ℚ) (2970497431685,2970497431713) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (8976901/16777216:ℚ) (3711372539315,3711372539343) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw5,pw5,![pw27,pw28,pw29,pw27]⟩

private def pw30 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw30.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-347789/2097152:ℚ), (942751/8388608:ℚ), (-14044787/16777216:ℚ)]

private def mixed_10001 : ℚ := (-48629/262144:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def pw35 := cornerPower qLo qHi (28073665/33554432:ℚ) (7537779353803,7537779353820) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2907841/33554432:ℚ) (207245801957,207245801965) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5480767/33554432:ℚ) (565951810517,565951810531) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (36462273/33554432:ℚ) (11407944342668,11407944342681) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw10,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (25854325/33554432:ℚ) (6615395223378,6615395223400) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (9077109/33554432:ℚ) (1259083642143,1259083642163) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (11894411/33554432:ℚ) (1932510549169,1932510549194) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (38437237/33554432:ℚ) (12402704179022,12402704179043) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw18,pw5,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (3749755/4194304:ℚ) (8372987850607,8372987850620) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (604027/4194304:ℚ) (463542894884,463542894897) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (968837/4194304:ℚ) (980201361187,980201361206) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (4274043/4194304:ℚ) (10302992428163,10302992428168) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw18,pw10,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap3Cap : ℚ := 4*(pw47.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw47 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw30.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(257643/2097152:ℚ), (-34277/4194304:ℚ), (-7762515/8388608:ℚ)]

private def mixed_1001000 : ℚ := (42433/262144:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 2 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw49,pw50,pw51] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half false true

private def pw52 := cornerPower qLo qHi (2018167/2097152:ℚ) (9409666339377,9409666339384) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (445303/2097152:ℚ) (857750519227,857750519244) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (603273/2097152:ℚ) (1387878343604,1387878343626) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw10,pw10,![pw52,pw53,pw54,pw52]⟩

private def pw55 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw55.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_1001001 : Fin 3 → ℚ := ![(-465441/2097152:ℚ), (160275/2097152:ℚ), (-7400973/8388608:ℚ)]

private def mixed_1001001 : ℚ := (-269961/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 2 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw56,pw57,pw58] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def box_100101000 : RayRectangle := box_10010100.half false false

private def pw59 := cornerPower qLo qHi (30372149/33554432:ℚ) (8539093060332,8539093060344) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (1012021/33554432:ℚ) (38901723075,38901723079) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3182283/33554432:ℚ) (239092404724,239092404733) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (34566453/33554432:ℚ) (10482233339785,10482233339792) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw18,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (14514181/16777216:ℚ) (7948084801474,7948084801489) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (1931269/16777216:ℚ) (325023648936,325023648947) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (3311611/16777216:ℚ) (764025241104,764025241120) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (17659909/16777216:ℚ) (10846630384231,10846630384240) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw47,pw10,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower qLo qHi (31250905/33554432:ℚ) (8933976359827,8933976359836) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (1890777/33554432:ℚ) (104763055161,104763055167) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (4400679/33554432:ℚ) (399666930257,399666930268) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (33348057/33554432:ℚ) (9902693115884,9902693115888) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw47,pw18,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap6Cap : ℚ := 4*(pw71.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw71 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw55.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_100101000 : Fin 3 → ℚ := ![(245761/1048576:ℚ), (-50333/524288:ℚ), (-15893417/16777216:ℚ)]

private def mixed_100101000 : ℚ := (75941/131072:ℚ)

private def form_100101000 : CornerBilinear := cornerBilinearOf 2 shift_100101000 mixed_100101000

private theorem check_100101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101000) (cross:=mixed_100101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101000) (ps:=profiles) box_100101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw55,pw73,pw74] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_100101001 : RayRectangle := box_10010100.half false true

private def pw75 := cornerPower qLo qHi (8103719/8388608:ℚ) (9467096465046,9467096465052) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (763687/8388608:ℚ) (224084306308,224084306316) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1333465/8388608:ℚ) (542097405145,542097405158) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw18,pw18,![pw75,pw76,pw77,pw75]⟩

private def pw78 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw78.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_100101001 : Fin 3 → ℚ := ![(-38711/131072:ℚ), (34451/1048576:ℚ), (-958623/1048576:ℚ)]

private def mixed_100101001 : ℚ := (-194293/131072:ℚ)

private def form_100101001 : CornerBilinear := cornerBilinearOf 2 shift_100101001 mixed_100101001

private theorem check_100101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101001) (cross:=mixed_100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101001) (ps:=profiles) box_100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt8 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw79,pw30,pw80] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_split box_10010100 false check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw81 := cornerPower qLo qHi (7917739/8388608:ℚ) (9125051447198,9125051447207) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (53419/8388608:ℚ) (3306980437,3306980441) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (470869/8388608:ℚ) (104122615586,104122615592) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (8442027/8388608:ℚ) (10101118884640,10101118884644) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (32611025/33554432:ℚ) (9558055291665,9558055291671) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (1153745/33554432:ℚ) (47883445270,47883445275) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (3040559/33554432:ℚ) (222436841894,222436841902) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw47,pw47,![pw85,pw86,pw87,pw85]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw78.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1001010100 : Fin 3 → ℚ := ![(23597/524288:ℚ), (-250231/1048576:ℚ), (-16192547/16777216:ℚ)]

private def mixed_1001010100 : ℚ := (-61313/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw78,pw79,pw89] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw90 := cornerPower qLo qHi (32495129/33554432:ℚ) (9504272833909,9504272833915) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (10727/33554432:ℚ) (28848653,28848656) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1059303/33554432:ℚ) (41821510894,41821510899) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (33543705/33554432:ℚ) (9994933514908,9994933514911) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw71,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (16045983/16777216:ℚ) (9318056086109,9318056086116) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (317343/16777216:ℚ) (18569787171,18569787175) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1255521/16777216:ℚ) (164246905279,164246905286) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (16570271/16777216:ℚ) (9805203256938,9805203256942) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw71,pw47,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (16411015/16777216:ℚ) (9656261106186,9656261106191) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (158087/16777216:ℚ) (6153827839,6153827842) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (890489/16777216:ℚ) (95285769620,95285769626) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw71,pw71,![pw98,pw99,pw100,pw98]⟩

private def pw101 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap10Cap : ℚ := 4*(pw101.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw101 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw102.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_100101010100 : Fin 3 → ℚ := ![(36437/65536:ℚ), (-299885/524288:ℚ), (-8271043/8388608:ℚ)]

private def mixed_100101010100 : ℚ := (94109/16384:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 2 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw102,pw103,pw89] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def box_10010101010100 : RayRectangle := box_1001010101010.half true false

private def pw104 := cornerPower qLo qHi (32872833/33554432:ℚ) (9679961111131,9679961111136) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (157311/33554432:ℚ) (2035339764,2035339767) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (681599/33554432:ℚ) (20791855873,20791855877) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (33397121/33554432:ℚ) (9925795219930,9925795219934) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw101,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (16287619/16777216:ℚ) (9541436098460,9541436098466) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (34691/16777216:ℚ) (556113309,556113312) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (751741/16777216:ℚ) (72851365188,72851365193) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (16549763/16777216:ℚ) (9785976234815,9785976234819) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw101,pw71,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (33043787/33554432:ℚ) (9759869861765,9759869861770) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (13643/33554432:ℚ) (42232396,42232399) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1034933/33554432:ℚ) (40306860270,40306860274) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw101,pw101,![pw112,pw113,pw114,pw112]⟩

private def pw115 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap12Cap : ℚ := 4*(pw115.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw115 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw116 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw116.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010100 : Fin 3 → ℚ := ![(345/262144:ℚ), (-14445/32768:ℚ), (-16473321/16777216:ℚ)]

private def mixed_10010101010100 : ℚ := (-90845/4096:ℚ)

private def form_10010101010100 : CornerBilinear := cornerBilinearOf 2 shift_10010101010100 mixed_10010101010100

private theorem check_10010101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010100) (cross:=mixed_10010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010100) (ps:=profiles) box_10010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw102,pw78,pw88] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_10010101010101 : RayRectangle := box_1001010101010.half true true

private def box_100101010101010 : RayRectangle := box_10010101010101.half false false

private def pw117 := cornerPower qLo qHi (16578105/16777216:ℚ) (9812551602877,9812551602882) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (199111/16777216:ℚ) (8870684870,8870684873) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw117,pw118,pw118,pw117]⟩

private def pw119 := cornerPower qLo qHi (16479709/16777216:ℚ) (9720403095041,9720403095046) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (35363/16777216:ℚ) (573283766,573283769) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (428579/16777216:ℚ) (29898379203,29898379208) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (16610781/16777216:ℚ) (9843223820212,9843223820216) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw115,pw101,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (33358037/33554432:ℚ) (9907390654174,9907390654178) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (196395/33554432:ℚ) (2893222740,2893222743) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (458539/33554432:ℚ) (11092711997,11092712001) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (33095893/33554432:ℚ) (9784273869237,9784273869242) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw115,pw0,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap14Cap : ℚ := 4*(pw127.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw127 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := 4*(pw115.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw115 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101010 : Fin 3 → ℚ := ![(-70755/131072:ℚ), (-21233/262144:ℚ), (-8189497/8388608:ℚ)]

private def mixed_100101010101010 : ℚ := (-57621/1024:ℚ)

private def form_100101010101010 : CornerBilinear := cornerBilinearOf 2 shift_100101010101010 mixed_100101010101010

private theorem check_100101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101010) (cross:=mixed_100101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101010) (ps:=profiles) box_100101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw102,pw102,pw88] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_100101010101011 : RayRectangle := box_10010101010101.half false true

private def pw128 := cornerPower qLo qHi (33472209/33554432:ℚ) (9961189347944,9961189347947) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (82223/33554432:ℚ) (727861473,727861476) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (606511/33554432:ℚ) (17280292541,17280292545) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (32947921/33554432:ℚ) (9715029512173,9715029512178) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw101,pw0,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw132.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101011 : Fin 3 → ℚ := ![(4225/32768:ℚ), (-6667/16384:ℚ), (-16466649/16777216:ℚ)]

private def mixed_100101010101011 : ℚ := (-29803/2048:ℚ)

private def form_100101010101011 : CornerBilinear := cornerBilinearOf 2 shift_100101010101011 mixed_100101010101011

private theorem check_100101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101011) (cross:=mixed_100101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101011) (ps:=profiles) box_100101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw102,pw102,pw88] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_10010101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010101 :=
  adaptiveCornerCheck_split box_10010101010101 false check_100101010101010 check_100101010101011

private theorem check_1001010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_split box_1001010101010 true check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private def box_10010101010110 : RayRectangle := box_1001010101011.half true false

private def pw133 := cornerPower qLo qHi (33170309/33554432:ℚ) (9819165818998,9819165819002) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (140165/33554432:ℚ) (1695115803,1695115807) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1432699/33554432:ℚ) (67490615476,67490615481) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (32646021/33554432:ℚ) (9574317471508,9574317471514) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw71,pw101,![pw133,pw134,pw135,pw136]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw116.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010110 : Fin 3 → ℚ := ![(63973/65536:ℚ), (-326675/262144:ℚ), (-4182217/4194304:ℚ)]

private def mixed_10010101010110 : ℚ := (60135/2048:ℚ)

private def form_10010101010110 : CornerBilinear := cornerBilinearOf 2 shift_10010101010110 mixed_10010101010110

private theorem check_10010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010110) (cross:=mixed_10010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010110) (ps:=profiles) box_10010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt18 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw102,pw78,pw88] (by decide +kernel) (gx:=gap17Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_10010101010111 : RayRectangle := box_1001010101011.half true true

private def box_100101010101110 : RayRectangle := box_10010101010111.half true false

private def pw137 := cornerPower qLo qHi (8319601/8388608:ℚ) (9869930683567,9869930683571) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (3471/8388608:ℚ) (43420910,43420913) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (200079/8388608:ℚ) (26817404366,26817404370) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (8254065/8388608:ℚ) (9746986587687,9746986587692) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw101,pw115,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (16679319/16777216:ℚ) (9907673568249,9907673568253) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (33175/16777216:ℚ) (518090567,518090570) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (622185/16777216:ℚ) (53980273983,53980273988) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (16286103/16777216:ℚ) (9540028552729,9540028552735) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw71,pw115,![pw141,pw142,pw143,pw144]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw132.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw132 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101110 : Fin 3 → ℚ := ![(114099/131072:ℚ), (-149833/131072:ℚ), (-16701859/16777216:ℚ)]

private def mixed_100101010101110 : ℚ := (2893/128:ℚ)

private def form_100101010101110 : CornerBilinear := cornerBilinearOf 2 shift_100101010101110 mixed_100101010101110

private theorem check_100101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101110) (cross:=mixed_100101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101110) (ps:=profiles) box_100101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt27 pt26 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw102,pw78,pw88] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_100101010101111 : RayRectangle := box_10010101010111.half true true

private def box_1001010101011110 : RayRectangle := box_100101010101111.half true false

private def pw145 := cornerPower qLo qHi (33380357/33554432:ℚ) (9917899546904,9917899546908) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (43003/33554432:ℚ) (260549595,260549598) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (698363/33554432:ℚ) (21608181541,21608181544) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (32987141/33554432:ℚ) (9733365057937,9733365057942) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw101,pw127,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (33458911/33554432:ℚ) (9954917700006,9954917700009) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (35551/33554432:ℚ) (192707276,192707279) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (1144097/33554432:ℚ) (47250352870,47250352875) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (32541407/33554432:ℚ) (9525735073044,9525735073050) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw71,pw127,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw154 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw154.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw154 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011110 : Fin 3 → ℚ := ![(92635/131072:ℚ), (-38097/65536:ℚ), (-4157055/4194304:ℚ)]

private def mixed_1001010101011110 : ℚ := (105/64:ℚ)

private def form_1001010101011110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101011110 mixed_1001010101011110

private theorem check_1001010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011110) (cross:=mixed_1001010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011110) (ps:=profiles) box_1001010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw102,pw78,pw88] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1001010101011111 : RayRectangle := box_100101010101111.half true true

private def box_10010101010111110 : RayRectangle := box_1001010101011111.half false false

private def box_100101010101111100 : RayRectangle := box_10010101010111110.half true false

private def pw155 := cornerPower qLo qHi (16713697/16777216:ℚ) (9940059368195,9940059368198) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (30751/16777216:ℚ) (459386781,459386784) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (325663/16777216:ℚ) (19347332988,19347332992) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (16484321/16777216:ℚ) (9724715093255,9724715093260) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw101,pw153,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (33423305/33554432:ℚ) (9938132255903,9938132255906) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (55/33554432:ℚ) (6765,6768) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (917559/33554432:ℚ) (33305804354,33305804358) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (32767945/33554432:ℚ) (9631053594451,9631053594456) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw159,pw127,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (4185471/4194304:ℚ) (9966642027012,9966642027015) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (641/4194304:ℚ) (8955649,8955652) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (107137/4194304:ℚ) (29894951618,29894951622) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (4095359/4194304:ℚ) (9628690458096,9628690458102) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw159,pw153,![pw164,pw165,pw166,pw167]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw116.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw168 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw169 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1/256:ℚ) (-1/512:ℚ) pw169.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((-1/512:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101111100 : Fin 3 → ℚ := ![(7659/16384:ℚ), (12583/32768:ℚ), (-16557615/16777216:ℚ)]

private def mixed_100101010101111100 : ℚ := (-6713/128:ℚ)

private def form_100101010101111100 : CornerBilinear := cornerBilinearOf 2 shift_100101010101111100 mixed_100101010101111100

private theorem check_100101010101111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101111100) (cross:=mixed_100101010101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101111100) (ps:=profiles) box_100101010101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw102,pw102,pw88] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_100101010101111101 : RayRectangle := box_10010101010111110.half true true

private def box_1001010101011111010 : RayRectangle := box_100101010101111101.half false false

private def pw170 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (33461173/33554432:ℚ) (9955984409233,9955984409236) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (27723/33554432:ℚ) (129928307,129928310) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (748619/33554432:ℚ) (24124137286,24124137290) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (32871349/33554432:ℚ) (9679268509297,9679268509302) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw170,pw153,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (8377649/8388608:ℚ) (9979301731718,9979301731721) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (10959/8388608:ℚ) (268594163,268594166) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (174799/8388608:ℚ) (21649046630,21649046634) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (8213809/8388608:ℚ) (9671749543044,9671749543049) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw170,pw0,![pw175,pw176,pw177,pw178]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw116.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := 4*(pw168.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((-1/512:ℚ):ℝ) ((0:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw168 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011111010 : Fin 3 → ℚ := ![(27149/65536:ℚ), (6385/32768:ℚ), (-16541445/16777216:ℚ)]

private def mixed_1001010101011111010 : ℚ := (-36:ℚ)

private def form_1001010101011111010 : CornerBilinear := cornerBilinearOf 2 shift_1001010101011111010 mixed_1001010101011111010

private theorem check_1001010101011111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011111010) (cross:=mixed_1001010101011111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011111010) (ps:=profiles) box_1001010101011111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt25 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw102,pw102,pw88] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1001010101011111011 : RayRectangle := box_100101010101111101.half false true

private theorem check_1001010101011111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011111011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1001010101011111011) (main:=2) ![(965/524288:ℚ), (0:ℚ), (1:ℚ)] ![(43/16384:ℚ), (27/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101010101111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101111101 :=
  adaptiveCornerCheck_split box_100101010101111101 false check_1001010101011111010 check_1001010101011111011

private theorem check_10010101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010111110 :=
  adaptiveCornerCheck_split box_10010101010111110 true check_100101010101111100 check_100101010101111101

private def box_10010101010111111 : RayRectangle := box_1001010101011111.half false true

private theorem check_10010101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010111111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_10010101010111111) (main:=2) ![(323/131072:ℚ), (0:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw179 := cornerPower qLo qHi (33213927/33554432:ℚ) (9839638597402,9839638597406) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (708071/33554432:ℚ) (22086199891,22086199895) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (2437657/33554432:ℚ) (156704219466,156704219473) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (32165351/33554432:ℚ) (9351850550109,9351850550116) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw47,pw71,![pw179,pw180,pw181,pw182]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw102.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010110 : Fin 3 → ℚ := ![(259553/524288:ℚ), (-166469/262144:ℚ), (-16510143/16777216:ℚ)]

private def mixed_100101010110 : ℚ := (63581/8192:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt15 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw78,pw103,pw88] (by decide +kernel) (gx:=gap24Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def box_1001010101110 : RayRectangle := box_100101010111.half true false

private def box_10010101011100 : RayRectangle := box_1001010101110.half false false

private def pw183 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (33012109/33554432:ℚ) (9745044368470,9745044368475) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (506253/33554432:ℚ) (12977092009,12977092012) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (2115187/33554432:ℚ) (125143770043,125143770049) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (32487821/33554432:ℚ) (9500885253668,9500885253675) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw183,pw71,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (33339697/33554432:ℚ) (9898758736744,9898758736748) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (309553/33554432:ℚ) (5950832630,5950832633) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1787599/33554432:ℚ) (95847831065,95847831071) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (32291121/33554432:ℚ) (9409873718121,9409873718127) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw183,pw101,![pw188,pw189,pw190,pw191]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw102.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011100 : Fin 3 → ℚ := ![(113447/262144:ℚ), (-127517/262144:ℚ), (-8221989/8388608:ℚ)]

private def mixed_10010101011100 : ℚ := (20691/4096:ℚ)

private def form_10010101011100 : CornerBilinear := cornerBilinearOf 2 shift_10010101011100 mixed_10010101011100

private theorem check_10010101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011100) (cross:=mixed_10010101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011100) (ps:=profiles) box_10010101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt26 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw102,pw103,pw88] (by decide +kernel) (gx:=gap25Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_10010101011101 : RayRectangle := box_1001010101110.half false true

private theorem check_10010101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011101 :=
  adaptiveCornerCheck_omitted (r:=box_10010101011101) (main:=2) ![⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (9723070854223,9723070854231),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_split box_1001010101110 false check_10010101011100 check_10010101011101

private def box_1001010101111 : RayRectangle := box_100101010111.half true true

private def box_10010101011110 : RayRectangle := box_1001010101111.half true false

private theorem check_10010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_omitted (r:=box_10010101011110) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(8694593040,8694593044),
    (877914951986,877914952028),
    (585276634656,585276634690)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9448544411521,9448544411527),
    (9676371313717,9676371313726),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10010101011111 : RayRectangle := box_1001010101111.half true true

private theorem check_10010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_10010101011111) (main:=2) ![(1/256:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_10010101100 : RayRectangle := box_1001010110.half false false

private def pw192 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (3992313/4194304:ℚ) (9247531491732,9247531491740) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (322297/4194304:ℚ) (171282115170,171282115178) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (595207/4194304:ℚ) (452860746425,452860746438) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (4123385/4194304:ℚ) (9733336530226,9733336530231) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw192,pw18,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (8264449/8388608:ℚ) (9766428809720,9766428809725) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (400129/8388608:ℚ) (80442972200,80442972206) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (910591/8388608:ℚ) (296152352283,296152352293) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (8002305/8388608:ℚ) (9280004983999,9280004984006) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw192,pw47,![pw197,pw198,pw199,pw200]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw78.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101100 : Fin 3 → ℚ := ![(318345/524288:ℚ), (-49575/65536:ℚ), (-16782043/16777216:ℚ)]

private def mixed_10010101100 : ℚ := (60207/8192:ℚ)

private def form_10010101100 : CornerBilinear := cornerBilinearOf 2 shift_10010101100 mixed_10010101100

private theorem check_10010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101100) (cross:=mixed_10010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101100) (ps:=profiles) box_10010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt15 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw103,pw79,pw88] (by decide +kernel) (gx:=gap26Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010101101 : RayRectangle := box_1001010110.half false true

private def box_100101011010 : RayRectangle := box_10010101101.half true false

private def pw201 := cornerPower qLo qHi (32492155/33554432:ℚ) (9502894199989,9502894199996) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (2083451/33554432:ℚ) (122180865779,122180865786) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (4208005/33554432:ℚ) (372289755533,372289755545) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw192,pw192,![pw201,pw202,pw203,pw201]⟩

private def pw204 := cornerPower qLo qHi (8240235/8388608:ℚ) (9721114544823,9721114544828) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (638059/8388608:ℚ) (168538022138,168538022146) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1196949/8388608:ℚ) (456807385989,456807386001) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (7978091/8388608:ℚ) (9235538381156,9235538381164) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw18,pw192,![pw204,pw205,pw206,pw207]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw103.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw103.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_100101011010 : Fin 3 → ℚ := ![(9783/65536:ℚ), (-13031/131072:ℚ), (-4009455/4194304:ℚ)]

private def mixed_100101011010 : ℚ := (7587/16384:ℚ)

private def form_100101011010 : CornerBilinear := cornerBilinearOf 2 shift_100101011010 mixed_100101011010

private theorem check_100101011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011010) (cross:=mixed_100101011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011010) (ps:=profiles) box_100101011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt13 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw103,pw208,pw88] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_100101011011 : RayRectangle := box_10010101101.half true true

private def box_1001010110110 : RayRectangle := box_100101011011.half true false

private def pw209 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (32773263/33554432:ℚ) (9633531087998,9633531088004) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (1840271/33554432:ℚ) (100362467072,100362467078) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (3926897/33554432:ℚ) (333649004578,333649004589) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (32248975/33554432:ℚ) (9390415181459,9390415181466) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw192,pw209,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (4154675/4194304:ℚ) (9850662522728,9850662522732) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (288051/4194304:ℚ) (143346353216,143346353223) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (563917/4194304:ℚ) (415712230002,415712230014) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (3958067/4194304:ℚ) (9122119862689,9122119862698) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw18,pw209,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-5/64:ℚ) pw218.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-5/64:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw218 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010110110 : Fin 3 → ℚ := ![(83391/524288:ℚ), (-8227/65536:ℚ), (-1004931/1048576:ℚ)]

private def mixed_1001010110110 : ℚ := (581/1024:ℚ)

private def form_1001010110110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110110 mixed_1001010110110

private theorem check_1001010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110110) (cross:=mixed_1001010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110110) (ps:=profiles) box_1001010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt42 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw103,pw79,pw31] (by decide +kernel) (gx:=gap27Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1001010110111 : RayRectangle := box_100101011011.half true true

private def box_10010101101110 : RayRectangle := box_1001010110111.half false false

private def pw219 := cornerPower qLo qHi (7/64:ℚ) (299723761657,299723761667) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (33004295/33554432:ℚ) (9741388648844,9741388648849) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (2071303/33554432:ℚ) (121053663610,121053663617) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (4220153/33554432:ℚ) (373994640229,373994640241) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (31955719/33554432:ℚ) (9255432922207,9255432922215) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw219,pw209,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (8321481/8388608:ℚ) (9873465909276,9873465909280) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (457161/8388608:ℚ) (99359302421,99359302427) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (984631/8388608:ℚ) (335216126437,335216126448) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (7928265/8388608:ℚ) (9144286142028,9144286142037) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw219,pw47,![pw224,pw225,pw226,pw227]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (7/64:ℚ) pw103.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((7/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (-5/64:ℚ) (-1/16:ℚ) pw78.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-5/64:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101101110 : Fin 3 → ℚ := ![(713/4096:ℚ), (-39813/262144:ℚ), (-2014955/2097152:ℚ)]

private def mixed_10010101101110 : ℚ := (363/512:ℚ)

private def form_10010101101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101101110 mixed_10010101101110

private theorem check_10010101101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101101110) (cross:=mixed_10010101101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101101110) (ps:=profiles) box_10010101101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt40 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw78,pw79,pw31] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_10010101101111 : RayRectangle := box_1001010110111.half false true

private theorem check_10010101101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_10010101101111) (main:=2) ![(30399/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (18515/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110111 :=
  adaptiveCornerCheck_split box_1001010110111 false check_10010101101110 check_10010101101111

private theorem check_100101011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011011 :=
  adaptiveCornerCheck_split box_100101011011 true check_1001010110110 check_1001010110111

private theorem check_10010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101101 :=
  adaptiveCornerCheck_split box_10010101101 true check_100101011010 check_100101011011

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_split box_1001010110 false check_10010101100 check_10010101101

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def box_100101011100 : RayRectangle := box_10010101110.half false false

private def box_1001010111000 : RayRectangle := box_100101011100.half true false

private def pw228 := cornerPower qLo qHi (32908829/33554432:ℚ) (9696766507557,9696766507562) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (927261/33554432:ℚ) (33865697652,33865697656) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (2742755/33554432:ℚ) (188909424124,188909424132) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (32384541/33554432:ℚ) (9453058100229,9453058100236) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw47,pw183,![pw228,pw229,pw230,pw231]⟩

private def pw232 := cornerPower qLo qHi (8336585/8388608:ℚ) (9901885015093,9901885015097) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (341193/8388608:ℚ) (62489757053,62489757058) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (838455/8388608:ℚ) (259839058005,259839058014) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (7943369/8388608:ℚ) (9171912553521,9171912553529) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw192,pw183,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-3/64:ℚ) pw236.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw236 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111000 : Fin 3 → ℚ := ![(114557/524288:ℚ), (-13545/65536:ℚ), (-16205563/16777216:ℚ)]

private def mixed_1001010111000 : ℚ := (2315/2048:ℚ)

private def form_1001010111000 : CornerBilinear := cornerBilinearOf 2 shift_1001010111000 mixed_1001010111000

private theorem check_1001010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111000) (cross:=mixed_1001010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111000) (ps:=profiles) box_1001010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt47 pt40 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw78,pw55,pw88] (by decide +kernel) (gx:=gap26Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1001010111001 : RayRectangle := box_100101011100.half true true

private def box_10010101110010 : RayRectangle := box_1001010111001.half false false

private def pw237 := cornerPower qLo qHi (33125311/33554432:ℚ) (9798061813222,9798061813226) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (1143743/33554432:ℚ) (47227182917,47227182922) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (3050561/33554432:ℚ) (223597693167,223597693176) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (32076735/33554432:ℚ) (9311047730784,9311047730791) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw209,pw183,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (8355955/8388608:ℚ) (9938374963605,9938374963608) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (229491/8388608:ℚ) (33329107578,33329107582) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (688013/8388608:ℚ) (189925341950,189925341958) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (7962739/8388608:ℚ) (9207386810875,9207386810883) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw209,pw71,![pw241,pw242,pw243,pw244]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw78.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := cornerBlendUpper qHi (-3/64:ℚ) (-1/32:ℚ) pw102.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-3/64:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw102 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101110010 : Fin 3 → ℚ := ![(65429/262144:ℚ), (-34655/131072:ℚ), (-16260047/16777216:ℚ)]

private def mixed_10010101110010 : ℚ := (6589/4096:ℚ)

private def form_10010101110010 : CornerBilinear := cornerBilinearOf 2 shift_10010101110010 mixed_10010101110010

private theorem check_10010101110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110010) (cross:=mixed_10010101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110010) (ps:=profiles) box_10010101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt36 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw78,pw103,pw31] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_10010101110011 : RayRectangle := box_1001010111001.half false true

private theorem check_10010101110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_10010101110011) (main:=2) ![(1109/65536:ℚ), (1/256:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111001 :=
  adaptiveCornerCheck_split box_1001010111001 false check_10010101110010 check_10010101110011

private theorem check_100101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011100 :=
  adaptiveCornerCheck_split box_100101011100 true check_1001010111000 check_1001010111001

private def box_100101011101 : RayRectangle := box_10010101110.half false true

private theorem check_100101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_100101011101) (main:=2) ![(11877/524288:ℚ), (1/256:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_split box_10010101110 false check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_10010101111) (main:=2) ![(97/8192:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_1001011000 : RayRectangle := box_100101100.half true false

private def pw245 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (15654949/16777216:ℚ) (8960721281432,8960721281442) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (2023461/16777216:ℚ) (349956231633,349956231644) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (3219419/16777216:ℚ) (730589105403,730589105419) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (16703525/16777216:ℚ) (9930472771067,9930472771070) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw18,pw245,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower qLo qHi (31290901/33554432:ℚ) (8952105627481,8952105627491) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (6125077/33554432:ℚ) (674972270390,674972270405) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (8554987/33554432:ℚ) (1146242098073,1146242098092) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (33388053/33554432:ℚ) (9921523996484,9921523996487) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw245,pw10,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (4040883/4194304:ℚ) (9426480111870,9426480111877) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (633011/4194304:ℚ) (499288645435,499288645449) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (939853/4194304:ℚ) (934132329702,934132329720) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw245,pw245,![pw254,pw255,pw256,pw254]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw55.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw208.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw208 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011000 : Fin 3 → ℚ := ![(858495/1048576:ℚ), (-50917/65536:ℚ), (-9044047/8388608:ℚ)]

private def mixed_1001011000 : ℚ := (275695/65536:ℚ)

private def form_1001011000 : CornerBilinear := cornerBilinearOf 2 shift_1001011000 mixed_1001011000

private theorem check_1001011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011000) (cross:=mixed_1001011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011000) (ps:=profiles) box_1001011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw208,pw49,pw89] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_1001011001 : RayRectangle := box_100101100.half true true

private def pw257 := cornerPower qLo qHi (33380737/33554432:ℚ) (9918078497341,9918078497345) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (4020609/33554432:ℚ) (346356659993,346356660003) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (6465151/33554432:ℚ) (735326870682,735326870697) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (31283585/33554432:ℚ) (8948788439242,8948788439252) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw245,pw18,![pw257,pw258,pw259,pw260]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw55.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011001 : Fin 3 → ℚ := ![(185325/1048576:ℚ), (-39753/262144:ℚ), (-8060557/8388608:ℚ)]

private def mixed_1001011001 : ℚ := (51305/65536:ℚ)

private def form_1001011001 : CornerBilinear := cornerBilinearOf 2 shift_1001011001 mixed_1001011001

private theorem check_1001011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011001) (cross:=mixed_1001011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011001) (ps:=profiles) box_1001011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt13 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw79,pw30,pw88] (by decide +kernel) (gx:=gap35Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_split box_100101100 true check_1001011000 check_1001011001

private def box_100101101 : RayRectangle := box_10010110.half false true

private def box_1001011010 : RayRectangle := box_100101101.half true false

private def pw261 := cornerPower qLo qHi (16658847/16777216:ℚ) (9888406453770,9888406453774) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (3027359/16777216:ℚ) (662724723313,662724723328) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (4312673/16777216:ℚ) (1161219548551,1161219548571) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (15610271/16777216:ℚ) (8920222568743,8920222568753) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw10,pw245,![pw261,pw262,pw263,pw264]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw208.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw208 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw265 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_1001011010 : Fin 3 → ℚ := ![(85369/1048576:ℚ), (-7505/524288:ℚ), (-3942179/4194304:ℚ)]

private def mixed_1001011010 : ℚ := (9141/65536:ℚ)

private def form_1001011010 : CornerBilinear := cornerBilinearOf 2 shift_1001011010 mixed_1001011010

private theorem check_1001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011010) (cross:=mixed_1001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011010) (ps:=profiles) box_1001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt9 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw73,pw265,pw88] (by decide +kernel) (gx:=gap38Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_1001011011 : RayRectangle := box_100101101.half true true

private def box_10010110110 : RayRectangle := box_1001011011.half true false

private def box_100101101100 : RayRectangle := box_10010110110.half false false

private def pw266 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (32851437/33554432:ℚ) (9669977092820,9669977092825) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (4539885/33554432:ℚ) (419889570848,419889570860) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (6994451/33554432:ℚ) (833002808171,833002808188) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (31802861/33554432:ℚ) (9185360541324,9185360541332) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw245,pw266,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (16410753/16777216:ℚ) (9656016767737,9656016767742) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (2779265/16777216:ℚ) (578731641889,578731641903) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (4036479/16777216:ℚ) (1045578012191,1045578012210) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (15886465/16777216:ℚ) (9171662746507,9171662746515) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw271,pw245,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (33342867/33554432:ℚ) (9900250532687,9900250532691) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (5031315/33554432:ℚ) (494176984144,494176984157) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (7551597/33554432:ℚ) (940594027677,940594027695) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (31245715/33554432:ℚ) (8931624846452,8931624846461) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw271,pw266,![pw276,pw277,pw278,pw279]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw208.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw208 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw79.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101101100 : Fin 3 → ℚ := ![(23959/262144:ℚ), (-18157/524288:ℚ), (-7918933/8388608:ℚ)]

private def mixed_100101101100 : ℚ := (753/4096:ℚ)

private def form_100101101100 : CornerBilinear := cornerBilinearOf 2 shift_100101101100 mixed_100101101100

private theorem check_100101101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101100) (cross:=mixed_100101101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101100) (ps:=profiles) box_100101101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw208,pw30,pw31] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_100101101101 : RayRectangle := box_10010110110.half false true

private theorem check_100101101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101101 :=
  adaptiveCornerCheck_omitted (r:=box_100101101101) (main:=2) ![⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(613537095697,613537095711),
    (3756064194031,3756064194101),
    (3376097236044,3376097236114)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110110 :=
  adaptiveCornerCheck_split box_10010110110 false check_100101101100 check_100101101101

private def box_10010110111 : RayRectangle := box_1001011011.half true true

private theorem check_10010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110111 :=
  adaptiveCornerCheck_omitted (r:=box_10010110111) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw280 := cornerPower qLo qHi (32895929/33554432:ℚ) (9690742667758,9690742667763) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (3535801/33554432:ℚ) (282537601535,282537601545) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (5901383/33554432:ℚ) (636321358978,636321358993) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (31847353/33554432:ℚ) (9205736055193,9205736055201) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw266,pw18,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (16717955/16777216:ℚ) (9944073332077,9944073332081) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (1513603/16777216:ℚ) (220890546045,220890546054) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (2680701/16777216:ℚ) (546540699834,546540699848) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (15669379/16777216:ℚ) (8973815925184,8973815925194) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw266,pw192,![pw284,pw285,pw286,pw287]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw55.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110000 : Fin 3 → ℚ := ![(67567/524288:ℚ), (-11527/131072:ℚ), (-1999379/2097152:ℚ)]

private def mixed_100101110000 : ℚ := (6083/16384:ℚ)

private def form_100101110000 : CornerBilinear := cornerBilinearOf 2 shift_100101110000 mixed_100101110000

private theorem check_100101110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110000) (cross:=mixed_100101110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110000) (ps:=profiles) box_100101110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt42 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw55,pw208,pw31] (by decide +kernel) (gx:=gap41Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_100101110001 : RayRectangle := box_10010111000.half false true

private theorem check_100101110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110001 :=
  adaptiveCornerCheck_omitted (r:=box_100101110001) (main:=2) ![⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(299723761657,299723761667),
    (2962962962958,2962962963027),
    (2504042796019,2504042796085)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111000 :=
  adaptiveCornerCheck_split box_10010111000 false check_100101110000 check_100101110001

private def box_10010111001 : RayRectangle := box_1001011100.half true true

private theorem check_10010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111001 :=
  adaptiveCornerCheck_omitted (r:=box_10010111001) (main:=2) ![⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_split box_1001011100 true check_10010111000 check_10010111001

private def box_1001011101 : RayRectangle := box_100101110.half false true

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1001011101) (main:=2) ![(72011/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_100101111) (main:=2) ![(4705/131072:ℚ), (0:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw288 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (29934801/33554432:ℚ) (8345028722246,8345028722259) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (8963281/33554432:ℚ) (1234150527701,1234150527721) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (12008239/33554432:ℚ) (1961904592180,1961904592205) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (34129105/33554432:ℚ) (10272806576184,10272806576189) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw10,pw288,![pw289,pw290,pw291,pw292]⟩

private def pw293 := cornerPower qLo qHi (30243673/33554432:ℚ) (8481913704254,8481913704266) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (13466457/33554432:ℚ) (2352707017102,2352707017128) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (15893671/33554432:ℚ) (3059419131732,3059419131760) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (34437977/33554432:ℚ) (10420550070021,10420550070027) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw288,pw5,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (8075443/8388608:ℚ) (9414793569041,9414793569047) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (2832563/8388608:ℚ) (1789261513125,1789261513149) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (3458893/8388608:ℚ) (2455733773000,2455733773026) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw288,pw288,![pw297,pw298,pw299,pw297]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw30.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw50.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw300 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_10011000 : Fin 3 → ℚ := ![(-270701/2097152:ℚ), (39935/2097152:ℚ), (-7297647/8388608:ℚ)]

private def mixed_10011000 : ℚ := (-147/131072:ℚ)

private def form_10011000 : CornerBilinear := cornerBilinearOf 2 shift_10011000 mixed_10011000

private theorem check_10011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011000) (cross:=mixed_10011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011000) (ps:=profiles) box_10011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw300,pw19,pw74] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_10011001 : RayRectangle := box_1001100.half true true

private def box_100110010 : RayRectangle := box_10011001.half false false

private def pw301 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (31285389/33554432:ℚ) (8949606358765,8949606358775) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (10313869/33554432:ℚ) (1541625506381,1541625506403) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (12754803/33554432:ℚ) (2158713842697,2158713842722) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (33382541/33554432:ℚ) (9918928057250,9918928057253) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw301,pw288,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower qLo qHi (16647383/16777216:ℚ) (9877623217796,9877623217800) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (4064471/16777216:ℚ) (1057093591891,1057093591910) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (5372713/16777216:ℚ) (1645108066697,1645108066720) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (15598807/16777216:ℚ) (8909841857437,8909841857447) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw301,pw10,![pw306,pw307,pw308,pw309]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw30.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw30.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110010 : Fin 3 → ℚ := ![(368735/524288:ℚ), (-1644695/2097152:ℚ), (-9490387/8388608:ℚ)]

private def mixed_100110010 : ℚ := (173247/65536:ℚ)

private def form_100110010 : CornerBilinear := cornerBilinearOf 2 shift_100110010 mixed_100110010

private theorem check_100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110010) (cross:=mixed_100110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110010) (ps:=profiles) box_100110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt9 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw265,pw300,pw89] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_100110011 : RayRectangle := box_10011001.half false true

private def box_1001100110 : RayRectangle := box_100110011.half true false

private def pw310 := cornerPower qLo qHi (32285527/33554432:ℚ) (9407290148789,9407290148796) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (9216855/33554432:ℚ) (1289944817924,1289944817945) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (11754665/33554432:ℚ) (1896648102334,1896648102358) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw301,pw301,![pw310,pw311,pw312,pw310]⟩

private def pw313 := cornerPower qLo qHi (33297931/33554432:ℚ) (9879111486226,9879111486230) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (10229259/33554432:ℚ) (1521629029451,1521629029474) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (12839413/33554432:ℚ) (2181454501310,2181454501335) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (31200779/33554432:ℚ) (8911274553962,8911274553972) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw288,pw301,![pw313,pw314,pw315,pw316]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw265.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw265.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001100110 : Fin 3 → ℚ := ![(56067/1048576:ℚ), (28543/1048576:ℚ), (-1943307/2097152:ℚ)]

private def mixed_1001100110 : ℚ := (3979/65536:ℚ)

private def form_1001100110 : CornerBilinear := cornerBilinearOf 2 shift_1001100110 mixed_1001100110

private theorem check_1001100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100110) (cross:=mixed_1001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100110) (ps:=profiles) box_1001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt66 pt63 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw56,pw57,pw88] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_1001100111 : RayRectangle := box_100110011.half true true

private def box_10011001110 : RayRectangle := box_1001100111.half false false

private def box_100110011100 : RayRectangle := box_10011001110.half true false

private def pw317 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (4098617/4194304:ℚ) (9640834027157,9640834027163) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (1083961/4194304:ℚ) (1171123602591,1171123602611) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (1406407/4194304:ℚ) (1769529519770,1769529519793) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (3967545/4194304:ℚ) (9156765798109,9156765798118) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw301,pw317,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (4098931/4194304:ℚ) (9642004700259,9642004700265) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (1215347/4194304:ℚ) (1403958236928,1403958236950) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (1537165/4194304:ℚ) (2037287737184,2037287737209) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (3967859/4194304:ℚ) (9157914424889,9157914424897) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw322,pw301,![pw323,pw324,pw325,pw326]⟩

private def pw327 := cornerPower qLo qHi (33293651/33554432:ℚ) (9877098934412,9877098934416) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (9176403/33554432:ℚ) (1280983143207,1280983143227) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (11795117/33554432:ℚ) (1907003629168,1907003629192) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (31196499/33554432:ℚ) (8909337152057,8909337152067) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw322,pw317,![pw327,pw328,pw329,pw330]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw265.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw49.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw49 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110011100 : Fin 3 → ℚ := ![(30427/524288:ℚ), (8819/524288:ℚ), (-15603791/16777216:ℚ)]

private def mixed_100110011100 : ℚ := (603/8192:ℚ)

private def form_100110011100 : CornerBilinear := cornerBilinearOf 2 shift_100110011100 mixed_100110011100

private theorem check_100110011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110011100) (cross:=mixed_100110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110011100) (ps:=profiles) box_100110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw265,pw50,pw31] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_100110011101 : RayRectangle := box_10011001110.half true true

private theorem check_100110011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011101 :=
  adaptiveCornerCheck_omitted (r:=box_100110011101) (main:=2) ![⟨(1709780940572,1709780940595),
    (5064145854069,5064145854135),
    (5354505562457,5354505562521)⟩,⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001110 :=
  adaptiveCornerCheck_split box_10011001110 true check_100110011100 check_100110011101

private def box_10011001111 : RayRectangle := box_1001100111.half false true

private theorem check_10011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001111 :=
  adaptiveCornerCheck_omitted (r:=box_10011001111) (main:=2) ![⟨(1974967839573,1974967839597),
    (5354505562457,5354505562521),
    (5634096291049,5634096291111)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw331 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (31354033/33554432:ℚ) (8980749504547,8980749504557) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (14576817/33554432:ℚ) (2667505858205,2667505858232) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (16880463/33554432:ℚ) (3365904672605,3365904672633) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (33451185/33554432:ℚ) (9951274607201,9951274607204) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw331,pw5,![pw332,pw333,pw334,pw335]⟩

private def pw336 := cornerPower qLo qHi (33319681/33554432:ℚ) (9889341161444,9889341161448) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (12348161/33554432:ℚ) (2050653677230,2050653677255) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (14914815/33554432:ℚ) (2766202387301,2766202387328) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (31222529/33554432:ℚ) (8921122398177,8921122398186) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw331,pw288,![pw336,pw337,pw338,pw339]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw50.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw340 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_100110100 : Fin 3 → ℚ := ![(77005/262144:ℚ), (-515653/2097152:ℚ), (-17255517/16777216:ℚ)]

private def mixed_100110100 : ℚ := (92451/131072:ℚ)

private def form_100110100 : CornerBilinear := cornerBilinearOf 2 shift_100110100 mixed_100110100

private theorem check_100110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110100) (cross:=mixed_100110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110100) (ps:=profiles) box_100110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw57,pw340,pw89] (by decide +kernel) (gx:=gap50Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_100110101 : RayRectangle := box_10011010.half false true

private def box_1001101010 : RayRectangle := box_100110101.half true false

private def pw341 := cornerPower qLo qHi (32333743/33554432:ℚ) (9429567135614,9429567135620) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (13459375/33554432:ℚ) (2350746265395,2350746265421) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (15900753/33554432:ℚ) (3061580089432,3061580089460) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw331,pw331,![pw341,pw342,pw343,pw341]⟩

private def pw344 := cornerPower qLo qHi (16677729/16777216:ℚ) (9906176652419,9906176652423) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (7240545/16777216:ℚ) (2639794335632,2639794335658) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (8488095/16777216:ℚ) (3396207982673,3396207982701) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (15629153/16777216:ℚ) (8937330040254,8937330040263) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw5,pw331,![pw344,pw345,pw346,pw347]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw57.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw57.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw348 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw349 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_1001101010 : Fin 3 → ℚ := ![(41547/1048576:ℚ), (13545/262144:ℚ), (-7682647/8388608:ℚ)]

private def mixed_1001101010 : ℚ := (1049/32768:ℚ)

private def form_1001101010 : CornerBilinear := cornerBilinearOf 2 shift_1001101010 mixed_1001101010

private theorem check_1001101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101010) (cross:=mixed_1001101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101010) (ps:=profiles) box_1001101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt73 pt5 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw348,pw349,pw88] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_1001101011 : RayRectangle := box_100110101.half true true

private def box_10011010110 : RayRectangle := box_1001101011.half false false

private def box_100110101100 : RayRectangle := box_10011010110.half true false

private def pw350 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (16412951/16777216:ℚ) (9658066670186,9658066670191) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (6451479/16777216:ℚ) (2198591278350,2198591278375) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (7704297/16777216:ℚ) (2912751739466,2912751739494) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (15888663/16777216:ℚ) (9173674084512,9173674084521) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw331,pw350,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (16422245/16777216:ℚ) (9666736231097,9666736231102) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (6985061/16777216:ℚ) (2493693120872,2493693120898) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (8219291/16777216:ℚ) (3227327516318,3227327516346) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (15897957/16777216:ℚ) (9182180604012,9182180604020) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw355,pw331,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (16668015/16777216:ℚ) (9897033157054,9897033157057) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (6706543/16777216:ℚ) (2337945369359,2337945369384) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (7973521/16777216:ℚ) (3075718291904,3075718291931) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (15619439/16777216:ℚ) (8928527450108,8928527450118) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw355,pw350,![pw360,pw361,pw362,pw363]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw57.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw300.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw300 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110101100 : Fin 3 → ℚ := ![(22207/524288:ℚ), (23463/524288:ℚ), (-15417619/16777216:ℚ)]

private def mixed_100110101100 : ℚ := (619/16384:ℚ)

private def form_100110101100 : CornerBilinear := cornerBilinearOf 2 shift_100110101100 mixed_100110101100

private theorem check_100110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110101100) (cross:=mixed_100110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110101100) (ps:=profiles) box_100110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw57,pw19,pw31] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_100110101101 : RayRectangle := box_10011010110.half true true

private theorem check_100110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101101 :=
  adaptiveCornerCheck_omitted (r:=box_100110101101) (main:=2) ![⟨(2851796025968,2851796025995),
    (6165745954114,6165745954171),
    (6419674209098,6419674209153)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010110 :=
  adaptiveCornerCheck_split box_10011010110 true check_100110101100 check_100110101101

private def box_10011010111 : RayRectangle := box_1001101011.half false true

private theorem check_10011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010111 :=
  adaptiveCornerCheck_omitted (r:=box_10011010111) (main:=2) ![⟨(3169748692871,3169748692899),
    (6419674209098,6419674209153),
    (6666666666663,6666666666715)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw364 := cornerPower qLo qHi (8199721/8388608:ℚ) (9645470423826,9645470423832) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (2694697/8388608:ℚ) (1653210881112,1653210881135) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (3334615/8388608:ℚ) (2317362450155,2317362450181) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (7937577/8388608:ℚ) (9161314891304,9161314891312) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw288,pw322,![pw364,pw365,pw366,pw367]⟩

private def pw368 := cornerPower qLo qHi (4101319/4194304:ℚ) (9650909497505,9650909497510) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (1479879/4194304:ℚ) (1918269209543,1918269209568) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (1796921/4194304:ℚ) (2609313707448,2609313707475) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (3970247/4194304:ℚ) (9166651581050,9166651581058) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw350,pw288,![pw368,pw369,pw370,pw371]⟩

private def pw372 := cornerPower qLo qHi (33306815/33554432:ℚ) (9883289424954,9883289424958) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (11286719/33554432:ℚ) (1778377645318,1778377645342) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (13879105/33554432:ℚ) (2467991813933,2467991813959) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (31209663/33554432:ℚ) (8915296517171,8915296517181) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw350,pw322,![pw372,pw373,pw374,pw375]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw50.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw56.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110110000 : Fin 3 → ℚ := ![(803/16384:ℚ), (4247/131072:ℚ), (-3876699/4194304:ℚ)]

private def mixed_100110110000 : ℚ := (849/16384:ℚ)

private def form_100110110000 : CornerBilinear := cornerBilinearOf 2 shift_100110110000 mixed_100110110000

private theorem check_100110110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110110000) (cross:=mixed_100110110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110110000) (ps:=profiles) box_100110110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt78 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw50,pw57,pw31] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_100110110001 : RayRectangle := box_10011011000.half true true

private theorem check_100110110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110001 :=
  adaptiveCornerCheck_omitted (r:=box_100110110001) (main:=2) ![⟨(2254005459782,2254005459808),
    (5634096291049,5634096291111),
    (5904169184603,5904169184663)⟩,⟨(1709780940572,1709780940595),
    (5354505562457,5354505562521),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011000 :=
  adaptiveCornerCheck_split box_10011011000 true check_100110110000 check_100110110001

private def box_10011011001 : RayRectangle := box_1001101100.half false true

private theorem check_10011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011001 :=
  adaptiveCornerCheck_omitted (r:=box_10011011001) (main:=2) ![⟨(2546421912146,2546421912172),
    (5904169184603,5904169184663),
    (6165745954114,6165745954171)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_split box_1001101100 false check_10011011000 check_10011011001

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

private def box_10011100000 : RayRectangle := box_1001110000.half true false

private def box_100111000000 : RayRectangle := box_10011100000.half false false

private def pw376 := cornerPower qLo qHi (8200639/8388608:ℚ) (9647182015761,9647182015766) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (1647039/8388608:ℚ) (757623912995,757623913011) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (2285121/8388608:ℚ) (1273045046103,1273045046124) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (7938495/8388608:ℚ) (9162994260653,9162994260661) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw10,pw271,![pw376,pw377,pw378,pw379]⟩

private def pw380 := cornerPower qLo qHi (32792243/33554432:ℚ) (9642375206855,9642375206861) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (7626419/33554432:ℚ) (955407836597,955407836615) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (10199373/33554432:ℚ) (1514588910906,1514588910928) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (31743667/33554432:ℚ) (9158277954393,9158277954402) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw317,pw10,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (16651157/16777216:ℚ) (9881172627780,9881172627784) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (3543957/16777216:ℚ) (850713782813,850713782830) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (4844651/16777216:ℚ) (1396304865993,1396304866014) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (15602581/16777216:ℚ) (8913258741384,8913258741394) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw317,pw271,![pw384,pw385,pw386,pw387]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw30.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap58Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw73.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111000000 : Fin 3 → ℚ := ![(37221/524288:ℚ), (-525/131072:ℚ), (-1963999/2097152:ℚ)]

private def mixed_100111000000 : ℚ := (1813/16384:ℚ)

private def form_100111000000 : CornerBilinear := cornerBilinearOf 2 shift_100111000000 mixed_100111000000

private theorem check_100111000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111000000) (cross:=mixed_100111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111000000) (ps:=profiles) box_100111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw30,pw265,pw31] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_100111000001 : RayRectangle := box_10011100000.half false true

private theorem check_100111000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000001 :=
  adaptiveCornerCheck_omitted (r:=box_100111000001) (main:=2) ![⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100000 :=
  adaptiveCornerCheck_split box_10011100000 false check_100111000000 check_100111000001

private def box_10011100001 : RayRectangle := box_1001110000.half true true

private theorem check_10011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100001 :=
  adaptiveCornerCheck_omitted (r:=box_10011100001) (main:=2) ![⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_split box_1001110000 true check_10011100000 check_10011100001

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

def weights : Fin 12 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)], ![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)], ![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)], ![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)], ![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]]

theorem verified (x y : ℝ) (hx : ((0:ℚ):ℝ)≤x ∧ x≤((1/2:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_100.horizontal.Contains x := hx
  have hY : box_100.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_100 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG5RationalPack400Bin0P2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG5RationalPack400Bin0P3

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)]⟩,
  ⟨![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)],![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)]⟩,
  ⟨![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)],![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)],![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)],![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)],![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)],![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)]⟩,
  ⟨![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)]⟩,
  ⟨![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)],![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]⟩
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

private def box_111 : RayRectangle := ⟨⟨(1/2:ℚ),(1:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (39502633/33554432:ℚ) (12951976378474,12951976378499) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (5948201/33554432:ℚ) (644341093731,644341093746) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (10829015/33554432:ℚ) (1665437480255,1665437480278) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (22725417/33554432:ℚ) (5392176109352,5392176109378) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (54558037/33554432:ℚ) (21607255229544,21607255229659) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (12550827/33554432:ℚ) (2104253707725,2104253707750) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4226389/33554432:ℚ) (374870934353,374870934364) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw9]⟩

private def pw10 := cornerPower qLo qHi (46973195/33554432:ℚ) (17043679268421,17043679268485) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (13418763/33554432:ℚ) (2339513915471,2339513915496) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (20135669/33554432:ℚ) (4451239365657,4451239365685) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw6,pw1,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (66169497/33554432:ℚ) (29337157251162,29337157251377) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (939367/33554432:ℚ) (34569142307,34569142311) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw6,pw6,![pw13,pw14,pw14,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_111 : Fin 3 → ℚ := ![(459023/4194304:ℚ), (2931355/8388608:ℚ), (-15254855/16777216:ℚ)]

private def mixed_111 : ℚ := (-2070449/4194304:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 2 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

def weights : Fin 12 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)], ![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)], ![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)], ![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)], ![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/2:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_111.horizontal.Contains x := hx
  have hY : box_111.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_111 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG5RationalPack400Bin0P3
end

open HlawkaSchatten.Threshold

private theorem HlawkaHighG5RationalPack400Bin0Verified (x y : ℝ) (hr : ((((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ))) ∨
      ((((-1/2:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1/2:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ))) ∨
      ((((1/2:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)))) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (HlawkaHighG5RationalPack400Bin0P0.weights j i:ℝ))
      (fun k => (HlawkaHighG5RationalPack400Bin0P0.coeffs j k:ℝ)) (rayPoint 2 x y) h := by
  rcases hr with hr | hr | hr | hr
  · exact HlawkaHighG5RationalPack400Bin0P0.verified x y hr.1 hr.2
  · exact HlawkaHighG5RationalPack400Bin0P1.verified x y hr.1 hr.2
  · exact HlawkaHighG5RationalPack400Bin0P2.verified x y hr.1 hr.2
  · exact HlawkaHighG5RationalPack400Bin0P3.verified x y hr.1 hr.2

theorem solution :
    ∀ x y : ℝ,
      (((((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ))) ∨
      ((((-1/2:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1/2:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ))) ∨
      ((((1/2:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7063/15840:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7063/16000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(397/5280:ℚ), (1181/2640:ℚ), (2521/5280:ℚ), (0:ℚ)], ![(1191/16000:ℚ), (3543/8000:ℚ), (7563/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (289/660:ℚ), (769/1584:ℚ), (0:ℚ)], ![(607/8000:ℚ), (867/2000:ℚ), (769/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (1181/2640:ℚ), (433/880:ℚ), (0:ℚ)], ![(3/50:ℚ), (3543/8000:ℚ), (3897/8000:ℚ), (1/100:ℚ)], ![(133/1980:ℚ), (289/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(133/2000:ℚ), (867/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (4/9:ℚ), (49/99:ℚ), (0:ℚ)], ![(3/50:ℚ), (11/25:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(2521/5280:ℚ), (7063/15840:ℚ), (607/7920:ℚ)], ![(980836051/2097152000:ℚ), (3746779099/8388608000:ℚ), (718484697/8388608000:ℚ)], ![(2521/5280:ℚ), (1181/2640:ℚ), (397/5280:ℚ)], ![(3923300739/8388608000:ℚ), (3758875833/8388608000:ℚ), (176607857/2097152000:ℚ)], ![(769/1584:ℚ), (289/660:ℚ), (607/7920:ℚ)], ![(15946669/33554432:ℚ), (460418741/1048576000:ℚ), (359295411/4194304000:ℚ)], ![(433/880:ℚ), (1181/2640:ℚ), (2/33:ℚ)], ![(4043582207/8388608000:ℚ), (3759604123/8388608000:ℚ), (58542167/838860800:ℚ)], ![(49/99:ℚ), (289/660:ℚ), (133/1980:ℚ)], ![(16233509/33554432:ℚ), (3690283133/8388608000:ℚ), (639947617/8388608000:ℚ)], ![(49/99:ℚ), (4/9:ℚ), (2/33:ℚ)], ![(32541689/67108864:ℚ), (747095041/1677721600:ℚ), (58542167/838860800:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hr
  obtain ⟨h,H⟩ := HlawkaHighG5RationalPack400Bin0Verified x y hr
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj

#print axioms solution
