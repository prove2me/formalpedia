-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:23:34.011938+00:00
-- url     : https://prove2.me/submissions/d834332e-99f4-46af-b1a5-84feccc29db9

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

namespace HlawkaLowerHigh2QuadraticMixedChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)],![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)],![(1004265883/2097152000:ℚ), (65168559/167772160:ℚ), (556558259/4194304000:ℚ)]⟩,
  ⟨![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)],![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)]⟩,
  ⟨![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)],![(4020147477/8388608000:ℚ), (3302310163/8388608000:ℚ), (26653759/209715200:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(162332131/335544320:ℚ), (1608666071/4194304000:ℚ), (1112972583/8388608000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(16253955/33554432:ℚ), (1652401109/4194304000:ℚ), (127539629/1048576000:ℚ)]⟩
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

private def pw4 := cornerPower qLo qHi (10265825/33554432:ℚ) (1530259106199,1530259106221) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (23288607/33554432:ℚ) (5605506186021,5605506186046) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (43820257/33554432:ℚ) (15266406542333,15266406542380) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (10144173/16777216:ℚ) (4504852174889,4504852174916) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (6633043/16777216:ℚ) (2297464902499,2297464902524) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (1755565/16777216:ℚ) (279419386089,279419386099) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (18532781/16777216:ℚ) (11708551898400,11708551898416) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-1633913/8388608:ℚ), (1040849/8388608:ℚ), (-13533651/16777216:ℚ)]

private def mixed_000 : ℚ := (-550461/2097152:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw21 := cornerPower qLo qHi (16145991/33554432:ℚ) (3136757130401,3136757130429) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (631225/33554432:ℚ) (18409545726,18409545730) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (49700423/33554432:ℚ) (18638491450980,18638491451061) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw21,pw22,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (5777291/8388608:ℚ) (5537203788503,5537203788528) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (1582987/8388608:ℚ) (711459630697,711459630713) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (2611317/8388608:ℚ) (1572870523576,1572870523598) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (9971595/8388608:ℚ) (13151964659472,13151964659500) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(2609877/8388608:ℚ), (1221731/8388608:ℚ), (-13498825/16777216:ℚ)]

private def mixed_0010 : ℚ := (592221/2097152:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw16,pw31,pw32] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw33 := cornerPower qLo qHi (9627709/16777216:ℚ) (4146788577157,4146788577184) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (1239101/16777216:ℚ) (160855357769,160855357776) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (2955203/16777216:ℚ) (637864077799,637864077814) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (22210621/16777216:ℚ) (15599587258969,15599587259019) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (25973883/33554432:ℚ) (6663947192094,6663947192115) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (7580549/33554432:ℚ) (946316022164,946316022182) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (808059/33554432:ℚ) (27229795253,27229795257) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (34362491/33554432:ℚ) (10384370798614,10384370798620) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-1491233/4194304:ℚ), (-905967/8388608:ℚ), (-3720551/4194304:ℚ)]

private def mixed_00110 : ℚ := (-1288055/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw44,pw45,pw46] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw47 := cornerPower qLo qHi (24285607/33554432:ℚ) (5990592697863,5990592697887) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (880217/33554432:ℚ) (31183184990,31183184994) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (41062823/33554432:ℚ) (13772078390650,13772078390683) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw47,pw48,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (27203103/33554432:ℚ) (7170675606486,7170675606505) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (2037279/33554432:ℚ) (117917185099,117917185105) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (6351329/33554432:ℚ) (714914221029,714914221044) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (35591711/33554432:ℚ) (10979268729029,10979268729039) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw50,pw51,pw52,pw53]⟩

private def gap4Cap : ℚ := 4*(pw41.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(1106529/2097152:ℚ), (100365/4194304:ℚ), (-7259913/8388608:ℚ)]

private def mixed_001110 : ℚ := (468125/524288:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw55,pw19,pw56] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw57 := cornerPower qLo qHi (3197999/4194304:ℚ) (6506098152173,6506098152195) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (52271/4194304:ℚ) (9585148518,9585148522) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (472017/4194304:ℚ) (313575762325,313575762335) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (4770863/4194304:ℚ) (12264733398770,12264733398790) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (14680373/16777216:ℚ) (8092811548222,8092811548237) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (2096843/16777216:ℚ) (370283880531,370283880542) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (309/16777216:ℚ) (313025,313028) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (16777525/16777216:ℚ) (10000291917353,10000291917356) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw41,pw3,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw66.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-1289711/2097152:ℚ), (-104433/262144:ℚ), (-15970393/16777216:ℚ)]

private def mixed_0011110 : ℚ := (-1044239/262144:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw42,pw66,pw68] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def pw69 := cornerPower qLo qHi (4054449/4194304:ℚ) (9476687787588,9476687787594) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (139855/4194304:ℚ) (45607793655,45607793660) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw69,pw70,pw70,pw69]⟩

private def gap6Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_0011111 : Fin 3 → ℚ := ![(-488847/1048576:ℚ), (-1038185/4194304:ℚ), (-1957297/2097152:ℚ)]

private def mixed_0011111 : ℚ := (-1455735/524288:ℚ)

private def form_0011111 : CornerBilinear := cornerBilinearOf 2 shift_0011111 mixed_0011111

private theorem check_0011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111) (cross:=mixed_0011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111) (ps:=profiles) box_0011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw66,pw55,pw72] (by decide +kernel) (gx:=gap6Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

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

private def pw73 := cornerPower qLo qHi (15636413/33554432:ℚ) (2981303655187,2981303655214) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (34695235/33554432:ℚ) (10544198261203,10544198261210) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (32413629/33554432:ℚ) (9466519229594,9466519229600) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw73,pw74,pw73,pw75]⟩

private def pw76 := cornerPower qLo qHi (25759485/33554432:ℚ) (6576974398055,6576974398077) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (24572163/33554432:ℚ) (6103012577663,6103012577686) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (8982269/33554432:ℚ) (1238296899691,1238296899711) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw76,pw77,pw78,pw76]⟩

private def gap7Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-1633913/8388608:ℚ), (1408459/4194304:ℚ), (-13533651/16777216:ℚ)]

private def mixed_0100 : ℚ := (-100551/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt14 pt3 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw79,pw80,pw81] (by decide +kernel) (gx:=gap0Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def pw82 := cornerPower qLo qHi (21470379/33554432:ℚ) (4927874453654,4927874453680) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (45638485/33554432:ℚ) (16282511560178,16282511560235) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw82,pw83,pw82,pw82]⟩

private def pw84 := cornerPower qLo qHi (15515151/16777216:ℚ) (8834226077766,8834226077776) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (18039281/16777216:ℚ) (11218253595127,11218253595139) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (7126543/16777216:ℚ) (2574221901297,2574221901323) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw84,pw85,pw86,pw86]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw87 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-2297613/8388608:ℚ), (920235/2097152:ℚ), (-14397673/16777216:ℚ)]

private def mixed_0101 : ℚ := (563149/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 2 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw88,pw89,pw71] (by decide +kernel) (gx:=gap0Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw90 := cornerPower qLo qHi (2851859/4194304:ℚ) (5425856356139,5425856356164) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (2391021/4194304:ℚ) (4103438017659,4103438017687) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (754707/4194304:ℚ) (659767187944,659767187959) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (3900435/4194304:ℚ) (8912497279431,8912497279441) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw90,pw91,pw92,pw93]⟩

private def pw94 := cornerPower qLo qHi (28436659/33554432:ℚ) (7692839128345,7692839128361) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (13506381/33554432:ℚ) (2363771823139,2363771823165) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (3270835/33554432:ℚ) (249722845888,249722845897) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw94,pw95,pw96,pw94]⟩

private def gap9Cap : ℚ := 4*(pw41.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw99 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-1491233/4194304:ℚ), (897639/2097152:ℚ), (-3720551/4194304:ℚ)]

private def mixed_011000 : ℚ := (31875/524288:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt18 pt8 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw98,pw45,pw99] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw100 := cornerPower qLo qHi (30902925/33554432:ℚ) (8776818333197,8776818333208) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (19428723/33554432:ℚ) (4206098772936,4206098772964) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (5737101/33554432:ℚ) (608475072904,608475072918) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (22514317/33554432:ℚ) (5313003243848,5313003243874) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw100,pw101,pw102,pw103]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw42.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw104 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_011001 : Fin 3 → ℚ := ![(-952915/2097152:ℚ), (2206385/4194304:ℚ), (-15293311/16777216:ℚ)]

private def mixed_011001 : ℚ := (478347/1048576:ℚ)

private def form_011001 : CornerBilinear := cornerBilinearOf 2 shift_011001 mixed_011001

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011001) (cross:=mixed_011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011001) (ps:=profiles) box_011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt15 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw104,pw105,pw87] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw106 := cornerPower qLo qHi (31240271/33554432:ℚ) (8929158494895,8929158494905) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (10702769/33554432:ℚ) (1634769144422,1634769144445) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1880143/33554432:ℚ) (103830728829,103830728836) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (27045967/33554432:ℚ) (7105136371068,7105136371088) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(-1289711/2097152:ℚ), (1449015/2097152:ℚ), (-15970393/16777216:ℚ)]

private def mixed_0110100 : ℚ := (583251/524288:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt19 pt12 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw44,pw66,pw110] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw111 := cornerPower qLo qHi (30191729/33554432:ℚ) (8458835849990,8458835850002) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (7557007/33554432:ℚ) (941662272138,941662272156) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (831601/33554432:ℚ) (28497838374,28497838378) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw111,pw112,pw113,pw111]⟩

private def pw114 := cornerPower qLo qHi (3888799/4194304:ℚ) (8870392654290,8870392654300) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (305505/4194304:ℚ) (157355074535,157355074543) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (43361/4194304:ℚ) (7127888245,7127888248) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (4150943/4194304:ℚ) (9836641655361,9836641655365) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw65,pw3,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (31777965/33554432:ℚ) (9173966464983,9173966464992) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (5970771/33554432:ℚ) (648220472676,648220472691) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (320685/33554432:ℚ) (6293566310,6293566314) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (29680813/33554432:ℚ) (8233084086941,8233084086955) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw65,pw41,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw123 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw123.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw123 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def shift_011010100 : Fin 3 → ℚ := ![(-350535/524288:ℚ), (1592989/2097152:ℚ), (-8041411/8388608:ℚ)]

private def mixed_011010100 : ℚ := (81705/65536:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 2 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw42,pw124,pw110] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw125 := cornerPower qLo qHi (31476477/33554432:ℚ) (9036400273919,9036400273928) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (4175107/33554432:ℚ) (367687210469,367687210480) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (19197/33554432:ℚ) (72565951,72565954) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw125,pw126,pw127,pw125]⟩

private def pw128 := cornerPower qLo qHi (1988717/2097152:ℚ) (9192965749776,9192965749784) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (108435/2097152:ℚ) (91413106420,91413106426) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (42899/2097152:ℚ) (21023678169,21023678173) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (2054253/2097152:ℚ) (9677727955850,9677727955856) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw122,pw3,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (32445719/33554432:ℚ) (9481377802256,9481377802262) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (3205865/33554432:ℚ) (241906675756,241906675766) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (60137/33554432:ℚ) (443332025,443332028) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (31397143/33554432:ℚ) (9000328516311,9000328516320) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw122,pw65,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw124.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := 4*(pw122.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw122 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw137 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_01101010100 : Fin 3 → ℚ := ![(-23099/65536:ℚ), (162167/1048576:ℚ), (-1968917/2097152:ℚ)]

private def mixed_01101010100 : ℚ := (-130081/16384:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw66,pw124,pw137] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def pw138 := cornerPower qLo qHi (32134439/33554432:ℚ) (9337609787322,9337609787329) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (2468569/33554432:ℚ) (159865471996,159865472003) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (371417/33554432:ℚ) (7943111958,7943111961) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw122,pw122,![pw138,pw139,pw140,pw138]⟩

private def pw141 := cornerPower qLo qHi (32912775/33554432:ℚ) (9698609424709,9698609424714) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1690233/33554432:ℚ) (87706223713,87706223719) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (641657/33554432:ℚ) (18894091603,18894091607) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (31864199/33554432:ℚ) (9213455181460,9213455181468) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw122,![pw141,pw142,pw143,pw144]⟩

private def gap15Cap : ℚ := 4*(pw136.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw136 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := 4*(pw136.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw136 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_011010101010 : Fin 3 → ℚ := ![(-11479/65536:ℚ), (47105/524288:ℚ), (-1957297/2097152:ℚ)]

private def mixed_011010101010 : ℚ := (-20277/2048:ℚ)

private def form_011010101010 : CornerBilinear := cornerBilinearOf 2 shift_011010101010 mixed_011010101010

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010) (cross:=mixed_011010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010) (ps:=profiles) box_011010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt13 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw145,pw123,pw137] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def pw146 := cornerPower qLo qHi (16638967/16777216:ℚ) (9869709747475,9869709747479) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (1186825/16777216:ℚ) (150232882087,150232882094) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (138249/16777216:ℚ) (4975610587,4975610590) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (15590391/16777216:ℚ) (8902223965876,8902223965886) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw65,![pw146,pw147,pw148,pw149]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw124.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011 : Fin 3 → ℚ := ![(-200169/524288:ℚ), (159129/524288:ℚ), (-492825/524288:ℚ)]

private def mixed_011010101011 : ℚ := (-53879/16384:ℚ)

private def form_011010101011 : CornerBilinear := cornerBilinearOf 2 shift_011010101011 mixed_011010101011

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011) (cross:=mixed_011010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011) (ps:=profiles) box_011010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt27 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw66,pw124,pw71] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw150 := cornerPower qLo qHi (16314459/16777216:ℚ) (9566368658157,9566368658162) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (2559909/16777216:ℚ) (508025437568,508025437581) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (61531/16777216:ℚ) (1379190466,1379190469) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (14741595/16777216:ℚ) (8146368757847,8146368757861) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw122,pw41,![pw150,pw151,pw152,pw153]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw123.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw123 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010110 : Fin 3 → ℚ := ![(-563243/524288:ℚ), (491833/524288:ℚ), (-16572835/16777216:ℚ)]

private def mixed_01101010110 : ℚ := (118289/32768:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt24 pt27 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw45,pw124,pw71] (by decide +kernel) (gx:=gap13Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private def box_011010101110 : RayRectangle := box_01101010111.half false false

private def pw154 := cornerPower qLo qHi (4109641/4194304:ℚ) (9681965745788,9681965745793) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (346807/4194304:ℚ) (192381761372,192381761380) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (19127/4194304:ℚ) (1947969294,1947969298) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (3913033/4194304:ℚ) (8958165790805,8958165790815) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw136,pw65,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (2067455/2097152:ℚ) (9776490676539,9776490676544) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (291841/2097152:ℚ) (439041531771,439041531783) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (3071/2097152:ℚ) (321855835,321855838) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1838079/2097152:ℚ) (8114017805558,8114017805572) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw136,pw41,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw163 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw163.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_011010101110 : Fin 3 → ℚ := ![(-18789/32768:ℚ), (827471/1048576:ℚ), (-2038777/2097152:ℚ)]

private def mixed_011010101110 : ℚ := (-18953/16384:ℚ)

private def form_011010101110 : CornerBilinear := cornerBilinearOf 2 shift_011010101110 mixed_011010101110

private theorem check_011010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101110) (cross:=mixed_011010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101110) (ps:=profiles) box_011010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw164,pw124,pw87] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_011010101111 : RayRectangle := box_01101010111.half false true

private def box_0110101011110 : RayRectangle := box_011010101111.half true false

private def pw165 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (33017111/33554432:ℚ) (9747384781326,9747384781331) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (3683049/33554432:ℚ) (301412518935,301412518946) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (13033/33554432:ℚ) (39278932,39278935) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (30395671/33554432:ℚ) (8549577079697,8549577079709) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw136,pw165,![pw166,pw167,pw168,pw169]⟩

private def pw170 := cornerPower qLo qHi (4184827/4194304:ℚ) (9964211559410,9964211559413) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (402693/4194304:ℚ) (243784523370,243784523379) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (9477/4194304:ℚ) (640039266,640039269) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (3791611/4194304:ℚ) (8521604570256,8521604570268) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw165,![pw170,pw171,pw172,pw173]⟩

private def gap20Cap : ℚ := 4*(pw162.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw162 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw123.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw123 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101011110 : Fin 3 → ℚ := ![(-1079/16384:ℚ), (161803/262144:ℚ), (-8049677/8388608:ℚ)]

private def mixed_0110101011110 : ℚ := (-60699/8192:ℚ)

private def form_0110101011110 : CornerBilinear := cornerBilinearOf 2 shift_0110101011110 mixed_0110101011110

private theorem check_0110101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101011110) (cross:=mixed_0110101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101011110) (ps:=profiles) box_0110101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt30 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw66,pw124,pw87] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_0110101011111 : RayRectangle := box_011010101111.half true true

private theorem check_0110101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110101011111) (main:=2) ![(0:ℚ), (11877/524288:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101111 :=
  adaptiveCornerCheck_split box_011010101111 true check_0110101011110 check_0110101011111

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

private def pw174 := cornerPower qLo qHi (32706043/33554432:ℚ) (9602232652047,9602232652053) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (9236997/33554432:ℚ) (1294415639896,1294415639917) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (1248763/33554432:ℚ) (54282626596,54282626601) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (26414587/33554432:ℚ) (6844043803228,6844043803248) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw65,pw15,![pw174,pw175,pw176,pw177]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw66.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw178 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_011010110 : Fin 3 → ℚ := ![(-164531/262144:ℚ), (644769/1048576:ℚ), (-15779371/16777216:ℚ)]

private def mixed_011010110 : ℚ := (7529/8192:ℚ)

private def form_011010110 : CornerBilinear := cornerBilinearOf 2 shift_011010110 mixed_011010110

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010110) (cross:=mixed_011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010110) (ps:=profiles) box_011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt21 pt24 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw178,pw123,pw67] (by decide +kernel) (gx:=gap11Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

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

private def pw179 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (29656249/33554432:ℚ) (8222287171780,8222287171793) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (16481095/33554432:ℚ) (3240566288067,3240566288094) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (4490425/33554432:ℚ) (412662286011,412662286022) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (25461945/33554432:ℚ) (6456974390008,6456974390030) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw179,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower qLo qHi (4047987/4194304:ℚ) (9452759692026,9452759692033) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (1719181/4194304:ℚ) (2432670656055,2432670656082) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (377971/4194304:ℚ) (220493065652,220493065661) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (2999411/4194304:ℚ) (5877485144059,5877485144083) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw41,pw179,![pw184,pw185,pw186,pw187]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw42.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101100 : Fin 3 → ℚ := ![(-429195/1048576:ℚ), (257373/524288:ℚ), (-15131347/16777216:ℚ)]

private def mixed_01101100 : ℚ := (75965/262144:ℚ)

private def form_01101100 : CornerBilinear := cornerBilinearOf 2 shift_01101100 mixed_01101100

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101100) (cross:=mixed_01101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101100) (ps:=profiles) box_01101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt37 pt21 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw16,pw164,pw97] (by decide +kernel) (gx:=gap5Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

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

private def pw188 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (28387539/33554432:ℚ) (7671788459013,7671788459030) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (30332717/33554432:ℚ) (8521528428655,8521528428668) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (11610323/33554432:ℚ) (1859867151641,1859867151665) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (19998931/33554432:ℚ) (4403424951751,4403424951778) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw7,pw188,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (14150237/16777216:ℚ) (7634528570655,7634528570672) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (11015587/16777216:ℚ) (5133433419375,5133433419401) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (3664477/16777216:ℚ) (897021311827,897021311845) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (12053085/16777216:ℚ) (5920590557720,5920590557744) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw179,pw7,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (1930811/2097152:ℚ) (8772340220224,8772340220234) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (1739205/2097152:ℚ) (7433196625497,7433196625514) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (620091/2097152:ℚ) (1449700509140,1449700509162) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1144379/2097152:ℚ) (3828773876758,3828773876786) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw179,pw188,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw201.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw201 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0111000 : Fin 3 → ℚ := ![(-514941/2097152:ℚ), (854229/2097152:ℚ), (-14174533/16777216:ℚ)]

private def mixed_0111000 : ℚ := (1111/16384:ℚ)

private def form_0111000 : CornerBilinear := cornerBilinearOf 2 shift_0111000 mixed_0111000

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000) (cross:=mixed_0111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000) (ps:=profiles) box_0111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw67,pw201,pw43] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def pw202 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw202,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (3387697/4194304:ℚ) (7128304715408,7128304715427) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1290545/4194304:ℚ) (1544111627723,1544111627746) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (1855183/4194304:ℚ) (2744671321074,2744671321101) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (4436273/4194304:ℚ) (10929670923633,10929670923642) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw205,pw206,pw207,pw208]⟩

private def shift_10000 : Fin 3 → ℚ := ![(77325/1048576:ℚ), (1221731/8388608:ℚ), (-13498825/16777216:ℚ)]

private def mixed_10000 : ℚ := (6713/131072:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw17,pw89,pw46] (by decide +kernel) (gx:=gap9Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw209 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw209,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (31579453/33554432:ℚ) (9083300995424,9083300995433) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (14802237/33554432:ℚ) (2733182334943,2733182334970) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (18752195/33554432:ℚ) (3976339825477,3976339825504) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw212,pw213,pw214,pw212]⟩

private def shift_10001 : Fin 3 → ℚ := ![(-20301/131072:ℚ), (847599/4194304:ℚ), (-12539893/16777216:ℚ)]

private def mixed_10001 : ℚ := (-366059/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw104,pw43,pw88] (by decide +kernel) (gx:=gap10Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def pw215 := cornerPower qLo qHi (392117/524288:ℚ) (6310303539444,6310303539466) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (129973/524288:ℚ) (1096381317973,1096381317992) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (197707/524288:ℚ) (2131535188103,2131535188128) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (588725/524288:ℚ) (12016861921326,12016861921344) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw41,pw7,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (29031439/33554432:ℚ) (7949420166241,7949420166256) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (3865615/33554432:ℚ) (325434126904,325434126914) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (8717297/33554432:ℚ) (1180901280232,1180901280252) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (33225743/33554432:ℚ) (9845187327226,9845187327230) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(106701/524288:ℚ), (100365/4194304:ℚ), (-7259913/8388608:ℚ)]

private def mixed_1001000 : ℚ := (39497/131072:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 2 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw42,pw44,pw223] (by decide +kernel) (gx:=gap12Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half false true

private def pw224 := cornerPower qLo qHi (31263605/33554432:ℚ) (8939731508237,8939731508247) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (6097781/33554432:ℚ) (670210969903,670210969918) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (10679435/33554432:ℚ) (1629123788090,1629123788112) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw224,pw225,pw226,pw224]⟩

private def shift_1001001 : Fin 3 → ℚ := ![(-90273/524288:ℚ), (484431/4194304:ℚ), (-6865965/8388608:ℚ)]

private def mixed_1001001 : ℚ := (-113039/262144:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 2 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt43 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw19,pw80,pw99] (by decide +kernel) (gx:=gap22Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw227 := cornerPower qLo qHi (14828729/16777216:ℚ) (8222818455969,8222818455983) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (148665/16777216:ℚ) (5582731972,5582731975) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1948487/16777216:ℚ) (329628371650,329628371660) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (16925881/16777216:ℚ) (10140809050282,10140809050286) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw41,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (7859505/8388608:ℚ) (9018907910606,9018907910616) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (519473/8388608:ℚ) (121664572589,121664572596) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (1577679/8388608:ℚ) (707682200174,707682200189) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw231,pw232,pw233,pw231]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(91091/524288:ℚ), (-357203/2097152:ℚ), (-15334597/16777216:ℚ)]

private def mixed_10010100 : ℚ := (23887/131072:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt49 pt47 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw66,pw105,pw79] (by decide +kernel) (gx:=gap12Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw234 := cornerPower qLo qHi (31298555/33554432:ℚ) (8955576555821,8955576555831) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (158725/33554432:ℚ) (2064412445,2064412448) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (2255877/33554432:ℚ) (138591093755,138591093762) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (33395707/33554432:ℚ) (9925129150804,9925129150807) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw3,pw65,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (30376861/33554432:ℚ) (8541192871319,8541192871331) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (1016733/33554432:ℚ) (39189194199,39189194204) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (5274723/33554432:ℚ) (532602268547,532602268560) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (32474013/33554432:ℚ) (9494485853546,9494485853552) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw65,pw41,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower qLo qHi (15878729/16777216:ℚ) (9164585009910,9164585009918) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (150089/16777216:ℚ) (5667724436,5667724439) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (1947063/16777216:ℚ) (329246635576,329246635586) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw242,pw243,pw244,pw242]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(850173/1048576:ℚ), (-592521/1048576:ℚ), (-4040609/4194304:ℚ)]

private def mixed_1001010100 : ℚ := (65125/16384:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw124,pw45,pw110] (by decide +kernel) (gx:=gap14Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw245 := cornerPower qLo qHi (15736087/16777216:ℚ) (9034442410851,9034442410860) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (7447/16777216:ℚ) (48532775,48532778) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (1565417/16777216:ℚ) (232994792862,232994792871) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (16260375/16777216:ℚ) (9516152817126,9516152817133) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw122,pw65,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (4119177/4194304:ℚ) (9717597683425,9717597683430) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (75127/4194304:ℚ) (17032809589,17032809592) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (206199/4194304:ℚ) (84387341161,84387341167) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (3988105/4194304:ℚ) (9232087412073,9232087412081) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw122,pw3,![pw249,pw250,pw251,pw252]⟩

private def gap26Cap : ℚ := 4*(pw122.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw122 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010 : Fin 3 → ℚ := ![(101/8192:ℚ), (-88461/1048576:ℚ), (-1957297/2097152:ℚ)]

private def mixed_10010101010 : ℚ := (-344205/32768:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt13 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw145,pw137] (by decide +kernel) (gx:=gap16Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw253 := cornerPower qLo qHi (4040699/4194304:ℚ) (9425799805856,9425799805863) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (22533/4194304:ℚ) (2525732251,2525732254) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (284677/4194304:ℚ) (140694261730,140694261737) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw122,pw122,![pw253,pw254,pw255,pw253]⟩

private def pw256 := cornerPower qLo qHi (32576821/33554432:ℚ) (9542171005196,9542171005202) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (70965/33554432:ℚ) (576357287,576357290) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (3074763/33554432:ℚ) (226415838186,226415838195) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (31528245/33554432:ℚ) (9059966960814,9059966960823) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw65,pw122,![pw256,pw257,pw258,pw259]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(153557/262144:ℚ), (-363185/524288:ℚ), (-4046155/4194304:ℚ)]

private def mixed_100101010110 : ℚ := (34055/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt53 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw66,pw137] (by decide +kernel) (gx:=gap17Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def box_1001010101110 : RayRectangle := box_100101010111.half true false

private def pw260 := cornerPower qLo qHi (8164639/8388608:ℚ) (9580144802216,9580144802222) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (92897/8388608:ℚ) (7948908947,7948908950) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (486113/8388608:ℚ) (109515706980,109515706987) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (8033567/8388608:ℚ) (9337531032088,9337531032095) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw122,pw136,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (8257175/8388608:ℚ) (9752808018222,9752808018226) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (361/8388608:ℚ) (1201610,1201613) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (655721/8388608:ℚ) (175991940680,175991940688) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (7863959/8388608:ℚ) (9027010054179,9027010054189) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw65,pw136,![pw264,pw265,pw266,pw267]⟩

private def shift_1001010101110 : Fin 3 → ℚ := ![(35229/524288:ℚ), (48095/262144:ℚ), (-15725245/16777216:ℚ)]

private def mixed_1001010101110 : ℚ := (-118915/8192:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw145,pw71] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half true true

private def box_10010101011110 : RayRectangle := box_1001010101111.half false false

private def pw268 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (32838947/33554432:ℚ) (9664150640392,9664150640397) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (191197/33554432:ℚ) (2772797040,2772797043) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (2288349/33554432:ℚ) (141766277846,141766277853) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (31790371/33554432:ℚ) (9179643628694,9179643628702) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw268,pw136,![pw269,pw270,pw271,pw272]⟩

private def pw273 := cornerPower qLo qHi (8323769/8388608:ℚ) (9877768984508,9877768984512) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (64839/8388608:ℚ) (4495637129,4495637133) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (458055/8388608:ℚ) (99667439620,99667439626) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (7930553/8388608:ℚ) (9148469098213,9148469098222) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw268,pw3,![pw273,pw274,pw275,pw276]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw124.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011110 : Fin 3 → ℚ := ![(-19879/65536:ℚ), (144911/131072:ℚ), (-968305/1048576:ℚ)]

private def mixed_10010101011110 : ℚ := (-161269/4096:ℚ)

private def form_10010101011110 : CornerBilinear := cornerBilinearOf 2 shift_10010101011110 mixed_10010101011110

private theorem check_10010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011110) (cross:=mixed_10010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011110) (ps:=profiles) box_10010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt55 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw145,pw71] (by decide +kernel) (gx:=gap27Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_10010101011111 : RayRectangle := box_1001010101111.half false true

private def pw277 := cornerPower qLo qHi (4181961/4194304:ℚ) (9953397877284,9953397877287) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (12343/4194304:ℚ) (972928277,972928280) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (274487/4194304:ℚ) (132796148032,132796148039) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (3919817/4194304:ℚ) (8982793869148,8982793869158) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw65,pw3,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw281.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw281 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011111 : Fin 3 → ℚ := ![(25383/65536:ℚ), (-4397/4096:ℚ), (-2004503/2097152:ℚ)]

private def mixed_10010101011111 : ℚ := (29141/4096:ℚ)

private def form_10010101011111 : CornerBilinear := cornerBilinearOf 2 shift_10010101011111 mixed_10010101011111

private theorem check_10010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011111) (cross:=mixed_10010101011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011111) (ps:=profiles) box_10010101011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt59 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw145,pw71] (by decide +kernel) (gx:=gap28Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1001010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_split box_1001010101111 false check_10010101011110 check_10010101011111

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

private def pw282 := cornerPower qLo qHi (32588765/33554432:ℚ) (9547716672949,9547716672955) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (1131485/33554432:ℚ) (46427465291,46427465296) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (5159971/33554432:ℚ) (514354828320,514354828333) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (30491613/33554432:ℚ) (8592388657741,8592388657753) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw41,pw65,![pw282,pw283,pw284,pw285]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(447121/1048576:ℚ), (-561873/1048576:ℚ), (-1969923/2097152:ℚ)]

private def mixed_1001010110 : ℚ := (57463/16384:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt50 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw55,pw71] (by decide +kernel) (gx:=gap18Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def pw286 := cornerPower qLo qHi (16603661/16777216:ℚ) (9836537428127,9836537428131) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (350733/16777216:ℚ) (21760552235,21760552239) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (2270707/16777216:ℚ) (420113731556,420113731568) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (15030797/16777216:ℚ) (8401121003845,8401121003858) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw41,pw122,![pw286,pw287,pw288,pw289]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(618881/1048576:ℚ), (-495881/524288:ℚ), (-16189273/16777216:ℚ)]

private def mixed_10010101110 : ℚ := (100403/16384:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt57 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw164,pw71] (by decide +kernel) (gx:=gap18Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def box_1001010111100 : RayRectangle := box_100101011110.half false false

private def pw290 := cornerPower qLo qHi (32856543/33554432:ℚ) (9672359360824,9672359360829) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (350687/33554432:ℚ) (7252009651,7252009654) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (3843617/33554432:ℚ) (322503755527,322503755537) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (30759391/33554432:ℚ) (8712294443650,8712294443661) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw165,pw122,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (4151899/4194304:ℚ) (9840232579390,9840232579394) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (23131/4194304:ℚ) (2632793999,2632794002) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (435621/4194304:ℚ) (276126694341,276126694350) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (3824219/4194304:ℚ) (8638052157754,8638052157766) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw165,pw136,![pw294,pw295,pw296,pw297]⟩

private def shift_1001010111100 : Fin 3 → ℚ := ![(215513/262144:ℚ), (-376195/262144:ℚ), (-16516839/16777216:ℚ)]

private def mixed_1001010111100 : ℚ := (46615/4096:ℚ)

private def form_1001010111100 : CornerBilinear := cornerBilinearOf 2 shift_1001010111100 mixed_1001010111100

private theorem check_1001010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111100) (cross:=mixed_1001010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111100) (ps:=profiles) box_1001010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw66,pw71] (by decide +kernel) (gx:=gap21Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1001010111101 : RayRectangle := box_100101011110.half false true

private def box_10010101111010 : RayRectangle := box_1001010111101.half false false

private def pw298 := cornerPower qLo qHi (7/64:ℚ) (299723761657,299723761667) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (33026061/33554432:ℚ) (9751572962855,9751572962859) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (520205/33554432:ℚ) (13548490063,13548490066) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (4198387/33554432:ℚ) (370941978398,370941978409) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (30404621/33554432:ℚ) (8553567441941,8553567441953) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw298,pw122,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (33365683/33554432:ℚ) (9910990146070,9910990146073) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (335539/33554432:ℚ) (6761827461,6761827464) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (3858765/33554432:ℚ) (324520584194,324520584205) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (30219955/33554432:ℚ) (8471373312936,8471373312949) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw298,pw136,![pw303,pw304,pw305,pw306]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (7/64:ℚ) pw145.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((7/64:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111010 : Fin 3 → ℚ := ![(16335/32768:ℚ), (-210667/262144:ℚ), (-16007841/16777216:ℚ)]

private def mixed_10010101111010 : ℚ := (19027/4096:ℚ)

private def form_10010101111010 : CornerBilinear := cornerBilinearOf 2 shift_10010101111010 mixed_10010101111010

private theorem check_10010101111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111010) (cross:=mixed_10010101111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111010) (ps:=profiles) box_10010101111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw164,pw87] (by decide +kernel) (gx:=gap29Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_10010101111011 : RayRectangle := box_1001010111101.half false true

private theorem check_10010101111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010101111011) (main:=2) ![(30399/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111101 :=
  adaptiveCornerCheck_split box_1001010111101 false check_10010101111010 check_10010101111011

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_split box_100101011110 false check_1001010111100 check_1001010111101

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def box_10010101111100 : RayRectangle := box_1001010111110.half true false

private def pw307 := cornerPower qLo qHi (2078459/2097152:ℚ) (9859092865148,9859092865151) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (2309/2097152:ℚ) (204811555,204811558) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (149765/2097152:ℚ) (152505304974,152505304982) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1963771/2097152:ℚ) (9010868452027,9010868452036) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw65,pw162,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (33405895/33554432:ℚ) (9929928608852,9929928608856) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (113607/33554432:ℚ) (1215055534,1215055537) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (3294265/33554432:ℚ) (252564027366,252564027375) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (30522311/33554432:ℚ) (8606103487892,8606103487904) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw165,pw162,![pw311,pw312,pw313,pw314]⟩

private def pw315 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw316 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw316.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw316 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111100 : Fin 3 → ℚ := ![(204839/262144:ℚ), (-83727/65536:ℚ), (-514861/524288:ℚ)]

private def mixed_10010101111100 : ℚ := (35941/4096:ℚ)

private def form_10010101111100 : CornerBilinear := cornerBilinearOf 2 shift_10010101111100 mixed_10010101111100

private theorem check_10010101111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111100) (cross:=mixed_10010101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111100) (ps:=profiles) box_10010101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt69 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw66,pw87] (by decide +kernel) (gx:=gap21Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_10010101111101 : RayRectangle := box_1001010111110.half true true

private def box_100101011111010 : RayRectangle := box_10010101111101.half false false

private def box_1001010111110100 : RayRectangle := box_100101011111010.half true false

private def pw317 := cornerPower qLo qHi (33358069/33554432:ℚ) (9907405717744,9907405717748) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (65291/33554432:ℚ) (505045598,505045601) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (2293515/33554432:ℚ) (142273865025,142273865032) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (31391989/33554432:ℚ) (8997986926692,8997986926702) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw65,pw315,![pw317,pw318,pw319,pw320]⟩

private def pw321 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (8326883/8388608:ℚ) (9883626641822,9883626641826) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (3811/8388608:ℚ) (50352794,50352797) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (717085/8388608:ℚ) (202801434688,202801434696) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (7737059/8388608:ℚ) (8797223790306,8797223790317) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw321,pw162,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower qLo qHi (4178151/4194304:ℚ) (9939029107099,9939029107103) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (231/4194304:ℚ) (1776513,1776516) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (343833/4194304:ℚ) (189773542337,189773542345) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (3866855/4194304:ℚ) (8791189184844,8791189184855) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw321,pw315,![pw326,pw327,pw328,pw329]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw123.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw123 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw330 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw331 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw331.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw331 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111110100 : Fin 3 → ℚ := ![(90027/131072:ℚ), (22615/65536:ℚ), (-8177609/8388608:ℚ)]

private def mixed_1001010111110100 : ℚ := (-14951/1024:ℚ)

private def form_1001010111110100 : CornerBilinear := cornerBilinearOf 2 shift_1001010111110100 mixed_1001010111110100

private theorem check_1001010111110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111110100) (cross:=mixed_1001010111110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111110100) (ps:=profiles) box_1001010111110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw145,pw87] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1001010111110101 : RayRectangle := box_100101011111010.half true true

private def box_10010101111101010 : RayRectangle := box_1001010111110101.half true false

private def pw332 := cornerPower qLo qHi (33407463/33554432:ℚ) (9930667352954,9930667352957) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (81433/33554432:ℚ) (716808536,716808539) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (2244121/33554432:ℚ) (137448121893,137448121900) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (31375847/33554432:ℚ) (8990654672153,8990654672163) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw65,pw330,![pw332,pw333,pw334,pw335]⟩

private def pw336 := cornerPower qLo qHi (8372155/8388608:ℚ) (9968931168967,9968931168970) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (69/8388608:ℚ) (87239,87242) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (671813/8388608:ℚ) (182886371413,182886371421) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (7733179/8388608:ℚ) (8790232509603,8790232509614) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw321,pw330,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw341 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/256:ℚ) (-1/512:ℚ) pw341.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((-1/512:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw341 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101111101010 : Fin 3 → ℚ := ![(166969/262144:ℚ), (19723/16384:ℚ), (-16298941/16777216:ℚ)]

private def mixed_10010101111101010 : ℚ := (-7009/256:ℚ)

private def form_10010101111101010 : CornerBilinear := cornerBilinearOf 2 shift_10010101111101010 mixed_10010101111101010

private theorem check_10010101111101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101111101010) (cross:=mixed_10010101111101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101111101010) (ps:=profiles) box_10010101111101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt74 pt73 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw145,pw87] (by decide +kernel) (gx:=gap31Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_10010101111101011 : RayRectangle := box_1001010111110101.half true true

private theorem check_10010101111101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111101011 :=
  adaptiveCornerCheck_omitted (r:=box_10010101111101011) (main:=2) ![⟨(148795504765,148795504772),
    (1975308641971,1975308642033),
    (2250731490695,2250731490759)⟩,⟨(169350877,169350880),
    (260122948735,260122948755),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8923556679385,8923556679395),
    (9535302314482,9535302314493),
    (9641241459759,9641241459768)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001010111110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110101 :=
  adaptiveCornerCheck_split box_1001010111110101 true check_10010101111101010 check_10010101111101011

private theorem check_100101011111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111010 :=
  adaptiveCornerCheck_split box_100101011111010 true check_1001010111110100 check_1001010111110101

private def box_100101011111011 : RayRectangle := box_10010101111101.half false true

private theorem check_100101011111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101011111011) (main:=2) ![(1109/65536:ℚ), (0:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111101 :=
  adaptiveCornerCheck_split box_10010101111101 false check_100101011111010 check_100101011111011

private theorem check_1001010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_split box_1001010111110 true check_10010101111100 check_10010101111101

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private theorem check_1001010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001010111111) (main:=2) ![(11877/524288:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 false check_1001010111110 check_1001010111111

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

private def pw342 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (15121553/16777216:ℚ) (8481661670340,8481661670352) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (2538641/16777216:ℚ) (501352013090,501352013103) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (4801391/16777216:ℚ) (1376594888665,1376594888687) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (16170129/16777216:ℚ) (9432578718213,9432578718219) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw342,pw15,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (32340133/33554432:ℚ) (9432520933166,9432520933172) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (2980005/33554432:ℚ) (215456592485,215456592493) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (7505755/33554432:ℚ) (931560164038,931560164056) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (30242981/33554432:ℚ) (8481606107679,8481606107691) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw342,pw41,![pw347,pw348,pw349,pw350]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw66.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101100 : Fin 3 → ℚ := ![(456017/1048576:ℚ), (-928537/2097152:ℚ), (-15882267/16777216:ℚ)]

private def mixed_100101100 : ℚ := (154777/65536:ℚ)

private def form_100101100 : CornerBilinear := cornerBilinearOf 2 shift_100101100 mixed_100101100

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101100) (cross:=mixed_100101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101100) (ps:=profiles) box_100101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt50 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw164,pw19,pw137] (by decide +kernel) (gx:=gap34Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100101101 : RayRectangle := box_10010110.half false true

private def pw351 := cornerPower qLo qHi (16634649/16777216:ℚ) (9865650489209,9865650489213) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (1954585/16777216:ℚ) (331264926865,331264926876) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (4336871/16777216:ℚ) (1171563294633,1171563294653) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (14537497/16777216:ℚ) (7968331161523,7968331161538) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw15,pw41,![pw351,pw352,pw353,pw354]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101101 : Fin 3 → ℚ := ![(210745/1048576:ℚ), (-273877/2097152:ℚ), (-15146451/16777216:ℚ)]

private def mixed_100101101 : ℚ := (45667/65536:ℚ)

private def form_100101101 : CornerBilinear := cornerBilinearOf 2 shift_100101101 mixed_100101101

private theorem check_100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101) (cross:=mixed_100101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101) (ps:=profiles) box_100101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt77 pt48 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw45,pw178,pw71] (by decide +kernel) (gx:=gap35Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_split box_10010110 false check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def box_10010111000 : RayRectangle := box_1001011100.half true false

private def pw355 := cornerPower qLo qHi (32001953/33554432:ℚ) (9276665968537,9276665968545) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (1593249/33554432:ℚ) (79864843197,79864843203) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (5746783/33554432:ℚ) (610103426165,610103426179) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (30953377/33554432:ℚ) (8799540104322,8799540104332) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw41,pw165,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower qLo qHi (32879009/33554432:ℚ) (9682843725991,9682843725996) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (2470305/33554432:ℚ) (160043696504,160043696512) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (6966879/33554432:ℚ) (827804299056,827804299073) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (29733281/33554432:ℚ) (8256163496317,8256163496330) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw342,pw165,![pw359,pw360,pw361,pw362]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw145.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111000 : Fin 3 → ℚ := ![(246691/1048576:ℚ), (-89759/524288:ℚ), (-7656383/8388608:ℚ)]

private def mixed_10010111000 : ℚ := (25057/32768:ℚ)

private def form_10010111000 : CornerBilinear := cornerBilinearOf 2 shift_10010111000 mixed_10010111000

private theorem check_10010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111000) (cross:=mixed_10010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111000) (ps:=profiles) box_10010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt79 pt77 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw145,pw42,pw87] (by decide +kernel) (gx:=gap34Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_10010111001 : RayRectangle := box_1001011100.half true true

private def pw363 := cornerPower qLo qHi (8358171/8388608:ℚ) (9942552706576,9942552706579) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (493851/8388608:ℚ) (112291581042,112291581048) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (1603301/8388608:ℚ) (725984474828,725984474844) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (7309595/8388608:ℚ) (8039418824349,8039418824363) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw342,pw65,![pw363,pw364,pw365,pw366]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw123.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw123 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111001 : Fin 3 → ℚ := ![(270931/1048576:ℚ), (-64399/262144:ℚ), (-15429883/16777216:ℚ)]

private def mixed_10010111001 : ℚ := (33137/32768:ℚ)

private def form_10010111001 : CornerBilinear := cornerBilinearOf 2 shift_10010111001 mixed_10010111001

private theorem check_10010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111001) (cross:=mixed_10010111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111001) (ps:=profiles) box_10010111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt63 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw145,pw55,pw87] (by decide +kernel) (gx:=gap34Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_split box_1001011100 true check_10010111000 check_10010111001

private def box_1001011101 : RayRectangle := box_100101110.half false true

private def box_10010111010 : RayRectangle := box_1001011101.half true false

private def box_100101110100 : RayRectangle := box_10010111010.half false false

private def pw367 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (16400995/16777216:ℚ) (9646918184643,9646918184648) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (1720931/16777216:ℚ) (270732959494,270732959503) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (4046237/16777216:ℚ) (1049587052388,1049587052407) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (14828131/16777216:ℚ) (8222292884445,8222292884459) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw367,pw41,![pw368,pw369,pw370,pw371]⟩

private def pw372 := cornerPower qLo qHi (33331711/33554432:ℚ) (9895000908211,9895000908215) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (2923007/33554432:ℚ) (208961601878,208961601886) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (7562753/33554432:ℚ) (942797352267,942797352285) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (29137407/33554432:ℚ) (7995458944024,7995458944039) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw367,pw165,![pw372,pw373,pw374,pw375]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw45.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110100 : Fin 3 → ℚ := ![(99051/524288:ℚ), (-34759/262144:ℚ), (-15166999/16777216:ℚ)]

private def mixed_100101110100 : ℚ := (9155/16384:ℚ)

private def form_100101110100 : CornerBilinear := cornerBilinearOf 2 shift_100101110100 mixed_100101110100

private theorem check_100101110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110100) (cross:=mixed_100101110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110100) (ps:=profiles) box_100101110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt80 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw66,pw42,pw67] (by decide +kernel) (gx:=gap38Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_100101110101 : RayRectangle := box_10010111010.half false true

private theorem check_100101110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101110101) (main:=2) ![(46077/524288:ℚ), (11877/524288:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111010 :=
  adaptiveCornerCheck_split box_10010111010 false check_100101110100 check_100101110101

private def box_10010111011 : RayRectangle := box_1001011101.half true true

private theorem check_10010111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010111011) (main:=2) ![(72011/1048576:ℚ), (97/8192:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (24711/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_split box_1001011101 true check_10010111010 check_10010111011

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def box_10010111100 : RayRectangle := box_1001011110.half false false

private def box_100101111000 : RayRectangle := box_10010111100.half false false

private def box_1001011110000 : RayRectangle := box_100101111000.half true false

private def pw376 := cornerPower qLo qHi (4111661/4194304:ℚ) (9689509585355,9689509585360) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (113965/4194304:ℚ) (32970504318,32970504323) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (606931/4194304:ℚ) (467080090180,467080090193) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (3783981/4194304:ℚ) (8494441092446,8494441092459) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw41,pw268,![pw376,pw377,pw378,pw379]⟩

private def pw380 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (33002985/33554432:ℚ) (9740775824999,9740775825004) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (1545705/33554432:ℚ) (76120603687,76120603692) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (5794327/33554432:ℚ) (618122824551,618122824566) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (29857257/33554432:ℚ) (8310792221903,8310792221916) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw380,pw65,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (33295377/33554432:ℚ) (9877910520043,9877910520047) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1313809/33554432:ℚ) (58831887237,58831887242) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (5501935/33554432:ℚ) (569420193018,569420193032) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (29625361/33554432:ℚ) (8208718014902,8208718014916) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw380,pw268,![pw385,pw386,pw387,pw388]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw66.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap40Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-3/64:ℚ) pw281.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw281 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011110000 : Fin 3 → ℚ := ![(1239/4096:ℚ), (-90903/262144:ℚ), (-15566857/16777216:ℚ)]

private def mixed_1001011110000 : ℚ := (12131/8192:ℚ)

private def form_1001011110000 : CornerBilinear := cornerBilinearOf 2 shift_1001011110000 mixed_1001011110000

private theorem check_1001011110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011110000) (cross:=mixed_1001011110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011110000) (ps:=profiles) box_1001011110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt84 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw45,pw87] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_1001011110001 : RayRectangle := box_100101111000.half true true

private theorem check_1001011110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001011110001) (main:=2) ![(4705/131072:ℚ), (1/256:ℚ), (1:ℚ)] ![(27741/524288:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111000 :=
  adaptiveCornerCheck_split box_100101111000 true check_1001011110000 check_1001011110001

private def box_100101111001 : RayRectangle := box_10010111100.half false true

private theorem check_100101111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101111001) (main:=2) ![(53791/1048576:ℚ), (1/256:ℚ), (1:ℚ)] ![(74049/1048576:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111100 :=
  adaptiveCornerCheck_split box_10010111100 false check_100101111000 check_100101111001

private def box_10010111101 : RayRectangle := box_1001011110.half false true

private theorem check_10010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10010111101) (main:=2) ![(72011/1048576:ℚ), (1/256:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_split box_1001011110 false check_10010111100 check_10010111101

private def box_1001011111 : RayRectangle := box_100101111.half true true

private theorem check_1001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_omitted (r:=box_1001011111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7416262031325,7416262031343),
    (8451144436577,8451144436606),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 true check_1001011110 check_1001011111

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

private def pw389 := cornerPower qLo qHi (28985369/33554432:ℚ) (7929435245554,7929435245570) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (8013849/33554432:ℚ) (1033470236546,1033470236565) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (12957671/33554432:ℚ) (2213385860706,2213385860731) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (33179673/33554432:ℚ) (9823559629568,9823559629572) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw15,pw179,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (7369021/8388608:ℚ) (8143257018785,8143257018799) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (3174717/8388608:ℚ) (2143728516150,2143728516175) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (4165315/8388608:ℚ) (3296892238765,3296892238793) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (8417597/8388608:ℚ) (10054827804451,10054827804454) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw179,pw7,![pw393,pw394,pw395,pw396]⟩

private def pw397 := cornerPower qLo qHi (31360605/33554432:ℚ) (8983733253925,8983733253934) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (10389085/33554432:ℚ) (1559482606187,1559482606209) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (14776739/33554432:ℚ) (2725723904468,2725723904495) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw179,pw179,![pw397,pw398,pw399,pw397]⟩

private def shift_10011000 : Fin 3 → ℚ := ![(-70067/524288:ℚ), (214815/2097152:ℚ), (-3276173/4194304:ℚ)]

private def mixed_10011000 : ℚ := (-91/32768:ℚ)

private def form_10011000 : CornerBilinear := cornerBilinearOf 2 shift_10011000 mixed_10011000

private theorem check_10011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011000) (cross:=mixed_10011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011000) (ps:=profiles) box_10011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw44,pw16,pw79] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10011001 : RayRectangle := box_1001100.half true true

private def pw400 := cornerPower qLo qHi (16616693/16777216:ℚ) (9848777053643,9848777053648) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (4033781/16777216:ℚ) (1044470547822,1044470547841) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (6451979/16777216:ℚ) (2198861353143,2198861353169) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (14519541/16777216:ℚ) (7952737454249,7952737454264) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw179,pw15,![pw400,pw401,pw402,pw403]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011001 : Fin 3 → ℚ := ![(938281/2097152:ℚ), (-495997/1048576:ℚ), (-16725119/16777216:ℚ)]

private def mixed_10011001 : ℚ := (405455/262144:ℚ)

private def form_10011001 : CornerBilinear := cornerBilinearOf 2 shift_10011001 mixed_10011001

private theorem check_10011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011001) (cross:=mixed_10011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011001) (ps:=profiles) box_10011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt48 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw19,pw80,pw137] (by decide +kernel) (gx:=gap23Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_split box_1001100 true check_10011000 check_10011001

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def pw404 := cornerPower qLo qHi (33378863/33554432:ℚ) (9917196000688,9917196000691) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (12407343/33554432:ℚ) (2066253031861,2066253031886) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (16952785/33554432:ℚ) (3388789646787,3388789646814) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (29184559/33554432:ℚ) (8015976095711,8015976095726) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw7,pw179,![pw404,pw405,pw406,pw407]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw201.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw201 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw408 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_10011010 : Fin 3 → ℚ := ![(334227/2097152:ℚ), (-21351/1048576:ℚ), (-14948177/16777216:ℚ)]

private def mixed_10011010 : ℚ := (85111/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt89 pt45 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw80,pw408,pw110] (by decide +kernel) (gx:=gap42Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def box_1001101100 : RayRectangle := box_100110110.half true false

private def pw409 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (16144629/16777216:ℚ) (9409013269008,9409013269015) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (4610293/16777216:ℚ) (1290772539033,1290772539054) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (6924043/16777216:ℚ) (2459255163324,2459255163350) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (15096053/16777216:ℚ) (8459003261202,8459003261214) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw179,pw409,![pw410,pw411,pw412,pw413]⟩

private def pw414 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (16184273/16777216:ℚ) (9445659065419,9445659065426) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (5698513/16777216:ℚ) (1806003538027,1806003538050) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (7932975/16777216:ℚ) (3050965934814,3050965934841) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (15135697/16777216:ℚ) (8494239177339,8494239177351) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw414,pw179,![pw415,pw416,pw417,pw418]⟩

private def pw419 := cornerPower qLo qHi (33290727/33554432:ℚ) (9875724091165,9875724091169) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (10222055/33554432:ℚ) (1519930911585,1519930911607) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (14943769/33554432:ℚ) (2774718474409,2774718474436) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (29096423/33554432:ℚ) (7977641430692,7977641430707) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw414,pw409,![pw419,pw420,pw421,pw422]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw201.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw201 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw19.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101100 : Fin 3 → ℚ := ![(79467/1048576:ℚ), (81091/1048576:ℚ), (-14340653/16777216:ℚ)]

private def mixed_1001101100 : ℚ := (809/8192:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw178,pw16,pw87] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half true true

private def box_10011011010 : RayRectangle := box_1001101101.half false false

private def box_100110110100 : RayRectangle := box_10011011010.half true false

private def pw423 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (16379631/16777216:ℚ) (9627008955830,9627008955835) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (4321007/16777216:ℚ) (1164778201416,1164778201436) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (6689041/16777216:ℚ) (2328282400515,2328282400541) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (14806767/16777216:ℚ) (8203524581599,8203524581613) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw179,pw423,![pw424,pw425,pw426,pw427]⟩

private def pw428 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (32789555/33554432:ℚ) (9641122496271,9641122496277) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (9720883/33554432:ℚ) (1403525016645,1403525016667) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (14396365/33554432:ℚ) (2615356936009,2615356936036) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (29643827/33554432:ℚ) (8216829169335,8216829169349) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw428,pw409,![pw429,pw430,pw431,pw432]⟩

private def pw433 := cornerPower qLo qHi (33257597/33554432:ℚ) (9860151544155,9860151544159) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (9140349/33554432:ℚ) (1273015245472,1273015245493) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (13928323/33554432:ℚ) (2481877751274,2481877751300) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (29063293/33554432:ℚ) (7963249115581,7963249115596) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw428,pw423,![pw433,pw434,pw435,pw436]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw201.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw201 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw105.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw437 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_100110110100 : Fin 3 → ℚ := ![(43611/524288:ℚ), (7685/131072:ℚ), (-7221979/8388608:ℚ)]

private def mixed_100110110100 : ℚ := (981/8192:ℚ)

private def form_100110110100 : CornerBilinear := cornerBilinearOf 2 shift_100110110100 mixed_100110110100

private theorem check_100110110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110110100) (cross:=mixed_100110110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110110100) (ps:=profiles) box_100110110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw19,pw437,pw67] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_100110110101 : RayRectangle := box_10011011010.half true true

private theorem check_100110110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110110101) (main:=2) ![(109149/524288:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(125939/524288:ℚ), (17589/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011010 :=
  adaptiveCornerCheck_split box_10011011010 true check_100110110100 check_100110110101

private def box_10011011011 : RayRectangle := box_1001101101.half false true

private theorem check_10011011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011011011) (main:=2) ![(62031/262144:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(283237/1048576:ℚ), (166257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_split box_1001101101 false check_10011011010 check_10011011011

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 true check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half false true

private def box_1001101110 : RayRectangle := box_100110111.half true false

private def box_10011011100 : RayRectangle := box_1001101110.half false false

private def box_100110111000 : RayRectangle := box_10011011100.half true false

private def pw438 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (8206997/8388608:ℚ) (9659039450779,9659039450784) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (2701973/8388608:ℚ) (1660291524337,1660291524360) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (3851627/8388608:ℚ) (2912126773228,2912126773255) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (7420565/8388608:ℚ) (8233720267618,8233720267631) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw414,pw438,![pw439,pw440,pw441,pw442]⟩

private def pw443 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (32873433/33554432:ℚ) (9680241144019,9680241144024) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (11901913/33554432:ℚ) (1934442762547,1934442762572) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (16409639/33554432:ℚ) (3218325962835,3218325962862) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (29727705/33554432:ℚ) (8253709615963,8253709615976) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw443,pw179,![pw444,pw445,pw446,pw447]⟩

private def pw448 := cornerPower qLo qHi (33331489/33554432:ℚ) (9894896453183,9894896453186) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (11311393/33554432:ℚ) (1784543486629,1784543486653) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (15951583/33554432:ℚ) (3077106559153,3077106559181) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (29137185/33554432:ℚ) (7995362391530,7995362391545) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw443,pw438,![pw448,pw449,pw450,pw451]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw437.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw437 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap48Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw178.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110111000 : Fin 3 → ℚ := ![(36033/524288:ℚ), (22721/262144:ℚ), (-1783633/2097152:ℚ)]

private def mixed_100110111000 : ℚ := (693/8192:ℚ)

private def form_100110111000 : CornerBilinear := cornerBilinearOf 2 shift_100110111000 mixed_100110111000

private theorem check_100110111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110111000) (cross:=mixed_100110111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110111000) (ps:=profiles) box_100110111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt98 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw201,pw16,pw67] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_100110111001 : RayRectangle := box_10011011100.half true true

private theorem check_100110111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110111001) (main:=2) ![(4365/16384:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(157965/524288:ℚ), (193339/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011100 :=
  adaptiveCornerCheck_split box_10011011100 true check_100110111000 check_100110111001

private def box_10011011101 : RayRectangle := box_1001101110.half false true

private theorem check_10011011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011011101) (main:=2) ![(311965/1048576:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (27737/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101110 :=
  adaptiveCornerCheck_split box_1001101110 false check_10011011100 check_10011011101

private def box_1001101111 : RayRectangle := box_100110111.half true true

private theorem check_1001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001101111) (main:=2) ![(4365/16384:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (166257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_split box_100110111 true check_1001101110 check_1001101111

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 false check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def box_1001110000 : RayRectangle := box_100111000.half false false

private def pw452 := cornerPower qLo qHi (16125967/16777216:ℚ) (9391780847437,9391780847444) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (2494479/16777216:ℚ) (487599296373,487599296386) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (4845553/16777216:ℚ) (1396716932135,1396716932157) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (15077391/16777216:ℚ) (8442435040395,8442435040407) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw15,pw342,![pw452,pw453,pw454,pw455]⟩

private def pw456 := cornerPower qLo qHi (32245185/33554432:ℚ) (9388666091480,9388666091487) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (7079361/33554432:ℚ) (849087301186,849087301204) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (11795007/33554432:ℚ) (1906975441460,1906975441485) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (30148033/33554432:ℚ) (8439440421757,8439440421770) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw409,pw15,![pw456,pw457,pw458,pw459]⟩

private def pw460 := cornerPower qLo qHi (4152367/4194304:ℚ) (9841990655795,9841990655799) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (744495/4194304:ℚ) (645673757432,645673757446) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (1352657/4194304:ℚ) (1663546560533,1663546560556) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (3628079/4194304:ℚ) (7946466157023,7946466157038) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw409,pw342,![pw460,pw461,pw462,pw463]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw42.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw45.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001110000 : Fin 3 → ℚ := ![(31327/262144:ℚ), (1935/1048576:ℚ), (-14746633/16777216:ℚ)]

private def mixed_1001110000 : ℚ := (7289/32768:ℚ)

private def form_1001110000 : CornerBilinear := cornerBilinearOf 2 shift_1001110000 mixed_1001110000

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110000) (cross:=mixed_1001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110000) (ps:=profiles) box_1001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt101 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw55,pw201,pw87] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_1001110001 : RayRectangle := box_100111000.half false true

private def box_10011100010 : RayRectangle := box_1001110001.half false false

private def box_100111000100 : RayRectangle := box_10011100010.half true false

private def pw464 := cornerPower qLo qHi (8182329/8388608:ℚ) (9613064584691,9613064584696) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (1628729/8388608:ℚ) (744318126996,744318127012) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (2827719/8388608:ℚ) (1784414211562,1784414211586) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (7395897/8388608:ℚ) (8190380217774,8190380217788) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw409,pw367,![pw464,pw465,pw466,pw467]⟩

private def pw468 := cornerPower qLo qHi (4092319/4194304:ℚ) (9617364537495,9617364537500) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (946591/4194304:ℚ) (944769038525,944769038543) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (1543777/4194304:ℚ) (2051194608383,2051194608408) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (3699103/4194304:ℚ) (8194433396799,8194433396813) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw438,pw15,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (2076235/2097152:ℚ) (9842377598429,9842377598434) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (437835/2097152:ℚ) (835062938957,835062938974) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (741813/2097152:ℚ) (1925973052467,1925973052491) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (1814091/2097152:ℚ) (7946823723771,7946823723787) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw438,pw367,![pw472,pw473,pw474,pw475]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw19.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw55.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111000100 : Fin 3 → ℚ := ![(54305/524288:ℚ), (10927/524288:ℚ), (-14641187/16777216:ℚ)]

private def mixed_100111000100 : ℚ := (2923/16384:ℚ)

private def form_100111000100 : CornerBilinear := cornerBilinearOf 2 shift_100111000100 mixed_100111000100

private theorem check_100111000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111000100) (cross:=mixed_100111000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111000100) (ps:=profiles) box_100111000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt104 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw42,pw201,pw67] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_100111000101 : RayRectangle := box_10011100010.half true true

private theorem check_100111000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111000101) (main:=2) ![(20383/131072:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(193339/1048576:ℚ), (94519/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100010 :=
  adaptiveCornerCheck_split box_10011100010 true check_100111000100 check_100111000101

private def box_10011100011 : RayRectangle := box_1001110001.half false true

private theorem check_10011100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10011100011) (main:=2) ![(189927/1048576:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_split box_1001110001 false check_10011100010 check_10011100011

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private def box_1001110010 : RayRectangle := box_100111001.half false false

private def box_10011100100 : RayRectangle := box_1001110010.half true false

private def box_100111001000 : RayRectangle := box_10011100100.half false false

private def pw476 := cornerPower qLo qHi (4094569/4194304:ℚ) (9625746735878,9625746735884) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (555625/4194304:ℚ) (406065497142,406065497154) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (1148311/4194304:ℚ) (1283215200752,1283215200773) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (3701353/4194304:ℚ) (8202334746150,8202334746164) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw15,pw380,![pw476,pw477,pw478,pw479]⟩

private def pw480 := cornerPower qLo qHi (16367057/16777216:ℚ) (9615298274107,9615298274112) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (2735569/16777216:ℚ) (564376685542,564376685556) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (5128751/16777216:ℚ) (1528293180976,1528293180998) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (14794193/16777216:ℚ) (8192485707143,8192485707157) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw423,pw342,![pw480,pw481,pw482,pw483]⟩

private def pw484 := cornerPower qLo qHi (33233975/33554432:ℚ) (9849053712293,9849053712297) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (4922423/33554432:ℚ) (477332809083,477332809096) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (9757641/33554432:ℚ) (1411946044588,1411946044609) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (29039671/33554432:ℚ) (7952993118864,7952993118879) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw423,pw380,![pw484,pw485,pw486,pw487]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw42.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw164.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111001000 : Fin 3 → ℚ := ![(35325/262144:ℚ), (-9193/262144:ℚ), (-7436661/8388608:ℚ)]

private def mixed_100111001000 : ℚ := (4757/16384:ℚ)

private def form_100111001000 : CornerBilinear := cornerBilinearOf 2 shift_100111001000 mixed_100111001000

private theorem check_100111001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111001000) (cross:=mixed_100111001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111001000) (ps:=profiles) box_100111001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw45,pw19,pw67] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_100111001001 : RayRectangle := box_10011100100.half false true

private theorem check_100111001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111001001) (main:=2) ![(137767/1048576:ℚ), (53791/1048576:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (74049/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100100 :=
  adaptiveCornerCheck_split box_10011100100 false check_100111001000 check_100111001001

private def box_10011100101 : RayRectangle := box_1001110010.half true true

private theorem check_10011100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100101 :=
  adaptiveCornerCheck_omitted (r:=box_10011100101) (main:=2) ![⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (8856253776909,8856253776931),
    (9440428223900,9440428223913)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110010 :=
  adaptiveCornerCheck_split box_1001110010 true check_10011100100 check_10011100101

private def box_1001110011 : RayRectangle := box_100111001.half false true

private theorem check_1001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1001110011) (main:=2) ![(20383/131072:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (74049/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_split box_100111001 false check_1001110010 check_1001110011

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

private def pw488 := cornerPower qLo qHi (13866311/16777216:ℚ) (7393160810364,7393160810382) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (9672007/16777216:ℚ) (4177069961796,4177069961824) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (11299513/16777216:ℚ) (5344721350684,5344721350709) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (18060615/16777216:ℚ) (11239288835735,11239288835747) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw7,pw188,![pw488,pw489,pw490,pw491]⟩

private def pw492 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw188,pw0,![pw492,pw492,pw493,pw494]⟩

private def pw495 := cornerPower qLo qHi (16103557/16777216:ℚ) (9371102947012,9371102947020) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (11909253/16777216:ℚ) (5809001822684,5809001822708) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (13256571/16777216:ℚ) (6884561060615,6884561060635) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw188,pw188,![pw495,pw496,pw497,pw495]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw104.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101000 : Fin 3 → ℚ := ![(98523/1048576:ℚ), (166087/4194304:ℚ), (-14091073/16777216:ℚ)]

private def mixed_101000 : ℚ := (28095/131072:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt110 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw97,pw67,pw68] (by decide +kernel) (gx:=gap25Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def box_10100100 : RayRectangle := box_1010010.half true false

private def pw498 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (29819293/33554432:ℚ) (8294049660353,8294049660366) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (17236381/33554432:ℚ) (3479079202810,3479079202837) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (20512355/33554432:ℚ) (4583941244758,4583941244785) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (34013597/33554432:ℚ) (10217755609375,10217755609379) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw7,pw498,![pw499,pw500,pw501,pw502]⟩

private def pw503 := cornerPower qLo qHi (30149939/33554432:ℚ) (8440286098891,8440286098904) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (21761331/33554432:ℚ) (5034135720815,5034135720841) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (24376013/33554432:ℚ) (6025976902139,6025976902163) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (34344243/33554432:ℚ) (10375631786389,10375631786394) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw498,pw188,![pw503,pw504,pw505,pw506]⟩

private def pw507 := cornerPower qLo qHi (31869631/33554432:ℚ) (9215944726155,9215944726163) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (19286719/33554432:ℚ) (4157477711513,4157477711540) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (22656321/33554432:ℚ) (5366214144331,5366214144356) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw498,pw498,![pw507,pw508,pw509,pw507]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap57Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw17.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw510 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_10100100 : Fin 3 → ℚ := ![(1881709/2097152:ℚ), (-1457435/2097152:ℚ), (-5653415/4194304:ℚ)]

private def mixed_10100100 : ℚ := (366979/262144:ℚ)

private def form_10100100 : CornerBilinear := cornerBilinearOf 2 shift_10100100 mixed_10100100

private theorem check_10100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100100) (cross:=mixed_10100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100100) (ps:=profiles) box_10100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt113 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw89,pw104,pw510] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_10100101 : RayRectangle := box_1010010.half true true

private def box_101001010 : RayRectangle := box_10100101.half false false

private def pw511 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (7711057/8388608:ℚ) (8750410606299,8750410606310) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (4565329/8388608:ℚ) (3812630023094,3812630023122) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (5396143/8388608:ℚ) (4969480166389,4969480166415) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (8235345/8388608:ℚ) (9711972803634,9711972803639) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw511,pw498,![pw512,pw513,pw514,pw515]⟩

private def pw516 := cornerPower qLo qHi (2037457/2097152:ℚ) (9552614694185,9552614694191) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (988881/2097152:ℚ) (3037610805149,3037610805177) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (1239343/2097152:ℚ) (4344439131768,4344439131795) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (1906385/2097152:ℚ) (8597099790952,8597099790963) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw511,pw7,![pw516,pw517,pw518,pw519]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap59Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001010 : Fin 3 → ℚ := ![(49021/1048576:ℚ), (4631/32768:ℚ), (-13846437/16777216:ℚ)]

private def mixed_101001010 : ℚ := (1269/32768:ℚ)

private def form_101001010 : CornerBilinear := cornerBilinearOf 2 shift_101001010 mixed_101001010

private theorem check_101001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001010) (cross:=mixed_101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001010) (ps:=profiles) box_101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt45 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw408,pw89,pw110] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_101001011 : RayRectangle := box_10100101.half false true

private def box_1010010110 : RayRectangle := box_101001011.half true false

private def pw520 := cornerPower qLo qHi (7929369/8388608:ℚ) (9146304403370,9146304403378) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (4259353/8388608:ℚ) (3415640907694,3415640907722) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (5177831/8388608:ℚ) (4654614754129,4654614754156) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw511,pw511,![pw520,pw521,pw522,pw520]⟩

private def pw523 := cornerPower qLo qHi (16370405/16777216:ℚ) (9618415889871,9618415889877) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (9030373/16777216:ℚ) (3746472682049,3746472682077) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (10892571/16777216:ℚ) (5042868953582,5042868953608) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (15321829/16777216:ℚ) (8660396210292,8660396210303) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw498,pw511,![pw523,pw524,pw525,pw526]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw408.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw408 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap61Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw408.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw408 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw527 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_1010010110 : Fin 3 → ℚ := ![(43863/1048576:ℚ), (156707/1048576:ℚ), (-13757075/16777216:ℚ)]

private def mixed_1010010110 : ℚ := (2069/65536:ℚ)

private def form_1010010110 : CornerBilinear := cornerBilinearOf 2 shift_1010010110 mixed_1010010110

private theorem check_1010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010110) (cross:=mixed_1010010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010110) (ps:=profiles) box_1010010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt118 pt115 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw98,pw527,pw137] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_1010010111 : RayRectangle := box_101001011.half true true

private def box_10100101110 : RayRectangle := box_1010010111.half false false

private def pw528 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (4028633/4194304:ℚ) (9381227572493,9381227572500) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (2193625/4194304:ℚ) (3579620532577,3579620532605) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (2656039/4194304:ℚ) (4847335633108,4847335633134) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (3897561/4194304:ℚ) (8902090927591,8902090927601) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw528,pw511,![pw529,pw530,pw531,pw532]⟩

private def pw533 := cornerPower qLo qHi (16554801/16777216:ℚ) (9790698258890,9790698258894) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (8166193/16777216:ℚ) (3194345003778,3194345003805) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (10183887/16777216:ℚ) (4532837042492,4532837042519) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (14981937/16777216:ℚ) (8357878145423,8357878145436) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw528,pw7,![pw533,pw534,pw535,pw536]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (19/32:ℚ) pw408.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((19/32:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw408 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap63Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100101110 : Fin 3 → ℚ := ![(12191/262144:ℚ), (8961/65536:ℚ), (-3469619/4194304:ℚ)]

private def mixed_10100101110 : ℚ := (649/16384:ℚ)

private def form_10100101110 : CornerBilinear := cornerBilinearOf 2 shift_10100101110 mixed_10100101110

private theorem check_10100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100101110) (cross:=mixed_10100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100101110) (ps:=profiles) box_10100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt117 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw31,pw89,pw71] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_10100101111 : RayRectangle := box_1010010111.half false true

private def box_101001011110 : RayRectangle := box_10100101111.half true false

private def pw537 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (32668257/33554432:ℚ) (9584655547660,9584655547666) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (16939617/33554432:ℚ) (3384618613263,3384618613290) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (20809119/33554432:ℚ) (4689497486514,4689497486540) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (30571105/33554432:ℚ) (8627919608972,8627919608983) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw528,pw537,![pw538,pw539,pw540,pw541]⟩

private def pw542 := cornerPower qLo qHi (33179415/33554432:ℚ) (9823438560139,9823438560143) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (17450775/33554432:ℚ) (3547916570545,3547916570573) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (21346537/33554432:ℚ) (4882899265026,4882899265053) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (30033687/33554432:ℚ) (8388763253172,8388763253185) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw498,pw537,![pw542,pw543,pw544,pw545]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (19/32:ℚ) (5/8:ℚ) pw98.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((19/32:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap65Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw31.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001011110 : Fin 3 → ℚ := ![(11563/262144:ℚ), (73923/524288:ℚ), (-3458811/4194304:ℚ)]

private def mixed_101001011110 : ℚ := (147/4096:ℚ)

private def form_101001011110 : CornerBilinear := cornerBilinearOf 2 shift_101001011110 mixed_101001011110

private theorem check_101001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001011110) (cross:=mixed_101001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001011110) (ps:=profiles) box_101001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt122 pt119 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw408,pw89,pw87] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_101001011111 : RayRectangle := box_10100101111.half true true

private theorem check_101001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011111 :=
  adaptiveCornerCheck_omitted (r:=box_101001011111) (main:=2) ![⟨(4560896427484,4560896427511),
    (7371682281898,7371682281942),
    (7596218781107,7596218781148)⟩,⟨(3499936163738,3499936163766),
    (6907329645557,6907329645606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101111 :=
  adaptiveCornerCheck_split box_10100101111 true check_101001011110 check_101001011111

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

private def pw546 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (31178453/33554432:ℚ) (8901170087471,8901170087481) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (22789845/33554432:ℚ) (5416425770614,5416425770639) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (25444651/33554432:ℚ) (6450024696652,6450024696674) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (33275605/33554432:ℚ) (9868614965559,9868614965563) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw546,pw188,![pw547,pw548,pw549,pw550]⟩

private def pw551 := cornerPower qLo qHi (32895443/33554432:ℚ) (9690515750102,9690515750107) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (20312531/33554432:ℚ) (4513366502425,4513366502452) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (23727661/33554432:ℚ) (5773924857034,5773924857058) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (30798291/33554432:ℚ) (8729764084923,8729764084934) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw546,pw498,![pw551,pw552,pw553,pw554]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw17.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001100 : Fin 3 → ℚ := ![(18137/524288:ℚ), (43805/262144:ℚ), (-13567855/16777216:ℚ)]

private def mixed_101001100 : ℚ := (1351/65536:ℚ)

private def form_101001100 : CornerBilinear := cornerBilinearOf 2 shift_101001100 mixed_101001100

private theorem check_101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001100) (cross:=mixed_101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001100) (ps:=profiles) box_101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt115 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw527,pw43,pw110] (by decide +kernel) (gx:=gap66Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_101001101 : RayRectangle := box_10100110.half false true

private def box_1010011010 : RayRectangle := box_101001101.half true false

private def pw555 := cornerPower qLo qHi (32033463/33554432:ℚ) (9291147279048,9291147279056) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (21547703/33554432:ℚ) (4956032999518,4956032999544) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (24589641/33554432:ℚ) (6109894375909,6109894375932) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw546,pw546,![pw555,pw556,pw557,pw555]⟩

private def pw558 := cornerPower qLo qHi (4132629/4194304:ℚ) (9767944120915,9767944120920) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (2821909/4194304:ℚ) (5335819966715,5335819966740) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (3207403/4194304:ℚ) (6536447342513,6536447342534) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (3870485/4194304:ℚ) (8804273005009,8804273005019) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw188,pw546,![pw558,pw559,pw560,pw561]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw527.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw527 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap68Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw527.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw527 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011010 : Fin 3 → ℚ := ![(33019/1048576:ℚ), (90777/524288:ℚ), (-6745115/8388608:ℚ)]

private def mixed_1010011010 : ℚ := (273/16384:ℚ)

private def form_1010011010 : CornerBilinear := cornerBilinearOf 2 shift_1010011010 mixed_1010011010

private theorem check_1010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011010) (cross:=mixed_1010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011010) (ps:=profiles) box_1010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt126 pt112 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw18,pw54,pw137] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_1010011011 : RayRectangle := box_101001101.half true true

private def box_10100110110 : RayRectangle := box_1010011011.half false false

private def pw562 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (32547219/33554432:ℚ) (9528431753296,9528431753303) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (22061459/33554432:ℚ) (5144622422769,5144622422795) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (25124461/33554432:ℚ) (6321854381997,6321854382019) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (31498643/33554432:ℚ) (9046488274421,9046488274430) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw562,pw546,![pw563,pw564,pw565,pw566]⟩

private def pw567 := cornerPower qLo qHi (33408487/33554432:ℚ) (9931149809030,9931149809033) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (20825575/33554432:ℚ) (4695376660489,4695376660516) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (24263193/33554432:ℚ) (5981831935009,5981831935033) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (30262759/33554432:ℚ) (8490399124842,8490399124854) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw562,pw498,![pw567,pw568,pw569,pw570]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (23/32:ℚ) pw527.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((23/32:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw527 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap70Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw17.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110110 : Fin 3 → ℚ := ![(4591/131072:ℚ), (42733/262144:ℚ), (-13607699/16777216:ℚ)]

private def mixed_10100110110 : ℚ := (89/4096:ℚ)

private def form_10100110110 : CornerBilinear := cornerBilinearOf 2 shift_10100110110 mixed_10100110110

private theorem check_10100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110110) (cross:=mixed_10100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110110) (ps:=profiles) box_10100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt125 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw527,pw104,pw71] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_10100110111 : RayRectangle := box_1010011011.half false true

private def box_101001101110 : RayRectangle := box_10100110111.half true false

private def pw571 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (16488491/16777216:ℚ) (9728614450276,9728614450281) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (10721323/16777216:ℚ) (4917789552798,4917789552824) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (12347349/16777216:ℚ) (6151319854659,6151319854682) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (15439915/16777216:ℚ) (8766424409367,8766424409378) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw562,pw571,![pw572,pw573,pw574,pw575]⟩

private def pw576 := cornerPower qLo qHi (4186309/4194304:ℚ) (9969804981651,9969804981654) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (2744517/4194304:ℚ) (5105748868932,5105748868958) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (3153723/4194304:ℚ) (6363909785057,6363909785079) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (3793093/4194304:ℚ) (8526884333416,8526884333428) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw188,pw571,![pw576,pw577,pw578,pw579]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (23/32:ℚ) (3/4:ℚ) pw18.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((23/32:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap72Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw89.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001101110 : Fin 3 → ℚ := ![(17581/524288:ℚ), (10887/65536:ℚ), (-424079/524288:ℚ)]

private def mixed_101001101110 : ℚ := (323/16384:ℚ)

private def form_101001101110 : CornerBilinear := cornerBilinearOf 2 shift_101001101110 mixed_101001101110

private theorem check_101001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001101110) (cross:=mixed_101001101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001101110) (ps:=profiles) box_101001101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt130 pt127 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw527,pw43,pw71] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_101001101111 : RayRectangle := box_10100110111.half true true

private theorem check_101001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001101111) (main:=2) ![(618193/1048576:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (134555/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110111 :=
  adaptiveCornerCheck_split box_10100110111 true check_101001101110 check_101001101111

private theorem check_1010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011 :=
  adaptiveCornerCheck_split box_1010011011 false check_10100110110 check_10100110111

private theorem check_101001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101 :=
  adaptiveCornerCheck_split box_101001101 true check_1010011010 check_1010011011

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_split box_10100110 false check_101001100 check_101001101

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def box_10100111000 : RayRectangle := box_1010011100.half false false

private def pw580 := cornerPower qLo qHi (32382489/33554432:ℚ) (9452108757824,9452108757831) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (19799577/33554432:ℚ) (4334057145374,4334057145402) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (23192039/33554432:ℚ) (5568710558045,5568710558070) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (31333913/33554432:ℚ) (8971617111099,8971617111109) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw571,pw498,![pw580,pw581,pw582,pw583]⟩

private def pw584 := cornerPower qLo qHi (16626351/16777216:ℚ) (9857851449469,9857851449473) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (9286319/16777216:ℚ) (3916162468428,3916162468456) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (11160913/16777216:ℚ) (5241187103250,5241187103275) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (15053487/16777216:ℚ) (8421230462771,8421230462784) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw571,pw511,![pw584,pw585,pw586,pw587]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (21/32:ℚ) pw17.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((21/32:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100111000 : Fin 3 → ℚ := ![(10545/262144:ℚ), (158077/1048576:ℚ), (-13740245/16777216:ℚ)]

private def mixed_10100111000 : ℚ := (483/16384:ℚ)

private def form_10100111000 : CornerBilinear := cornerBilinearOf 2 shift_10100111000 mixed_10100111000

private theorem check_10100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100111000) (cross:=mixed_10100111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100111000) (ps:=profiles) box_10100111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt119 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw98,pw18,pw71] (by decide +kernel) (gx:=gap73Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_10100111001 : RayRectangle := box_1010011100.half false true

private def box_101001110010 : RayRectangle := box_10100111001.half true false

private def pw588 := cornerPower qLo qHi (32816635/33554432:ℚ) (9653745555206,9653745555211) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (19185147/33554432:ℚ) (4122828399912,4122828399939) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (22757893/33554432:ℚ) (5404394533045,5404394533070) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (30719483/33554432:ℚ) (8694385543988,8694385543999) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw571,pw528,![pw588,pw589,pw590,pw591]⟩

private def pw592 := cornerPower qLo qHi (33329151/33554432:ℚ) (9893796406471,9893796406475) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (19697663/33554432:ℚ) (4298752099733,4298752099760) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (23293953/33554432:ℚ) (5607545802099,5607545802124) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (30183423/33554432:ℚ) (8455147784850,8455147784863) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw546,pw528,![pw592,pw593,pw594,pw595]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (21/32:ℚ) (11/16:ℚ) pw89.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((21/32:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap75Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw98.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001110010 : Fin 3 → ℚ := ![(10047/262144:ℚ), (5059/32768:ℚ), (-13700119/16777216:ℚ)]

private def mixed_101001110010 : ℚ := (219/8192:ℚ)

private def form_101001110010 : CornerBilinear := cornerBilinearOf 2 shift_101001110010 mixed_101001110010

private theorem check_101001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110010) (cross:=mixed_101001110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110010) (ps:=profiles) box_101001110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt134 pt125 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw17,pw18,pw87] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_101001110011 : RayRectangle := box_10100111001.half true true

private theorem check_101001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001110011) (main:=2) ![(267227/524288:ℚ), (208817/524288:ℚ), (1:ℚ)] ![(18105/32768:ℚ), (459345/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111001 :=
  adaptiveCornerCheck_split box_10100111001 true check_101001110010 check_101001110011

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_split box_1010011100 false check_10100111000 check_10100111001

private def box_1010011101 : RayRectangle := box_101001110.half true true

private def box_10100111010 : RayRectangle := box_1010011101.half false false

private theorem check_10100111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111010 :=
  adaptiveCornerCheck_omitted (r:=box_10100111010) (main:=2) ![⟨(4937128221282,4937128221309),
    (7596218781107,7596218781148),
    (7816141442623,7816141442661)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9053944576526,9053944576545),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10100111011 : RayRectangle := box_1010011101.half false true

private theorem check_10100111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10100111011) (main:=2) ![(267227/524288:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(18105/32768:ℚ), (421659/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_split box_1010011101 false check_10100111010 check_10100111011

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 true check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half false true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101001111) (main:=2) ![(575753/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(664937/1048576:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_10101000 : RayRectangle := box_1010100.half true false

private def pw596 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (30518229/33554432:ℚ) (8604279322742,8604279322754) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (26323925/33554432:ℚ) (6806849464756,6806849464776) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (28202027/33554432:ℚ) (7592478407190,7592478407207) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (34712533/33554432:ℚ) (10552531655576,10552531655583) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw188,pw596,![pw597,pw598,pw599,pw600]⟩

private def pw601 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw596,pw0,![pw601,pw601,pw602,pw603]⟩

private def pw604 := cornerPower qLo qHi (16289197/16777216:ℚ) (9542901290130,9542901290136) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (14192045/16777216:ℚ) (7670311169456,7670311169473) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (15168083/16777216:ℚ) (8523064222111,8523064222123) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw596,pw596,![pw604,pw605,pw606,pw604]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw104.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap77Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw97.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101000 : Fin 3 → ℚ := ![(42419/2097152:ℚ), (106861/524288:ℚ), (-13067979/16777216:ℚ)]

private def mixed_10101000 : ℚ := (97/32768:ℚ)

private def form_10101000 : CornerBilinear := cornerBilinearOf 2 shift_10101000 mixed_10101000

private theorem check_10101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101000) (cross:=mixed_10101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101000) (ps:=profiles) box_10101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt136 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw87,pw71,pw99] (by decide +kernel) (gx:=gap76Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def box_101010010 : RayRectangle := box_10101001.half false false

private def pw607 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (15774149/16777216:ℚ) (9069101905854,9069101905863) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (13676997/16777216:ℚ) (7233818928058,7233818928077) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (14634555/16777216:ℚ) (8052815170575,8052815170590) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (16822725/16777216:ℚ) (10043026961545,10043026961548) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw607,pw596,![pw608,pw609,pw610,pw611]⟩

private def pw612 := cornerPower qLo qHi (33235905/33554432:ℚ) (9849960270918,9849960270922) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (24847297/33554432:ℚ) (6211675628393,6211675628416) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (27581503/33554432:ℚ) (7329410244946,7329410244964) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (31138753/33554432:ℚ) (8883212820622,8883212820632) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw607,pw188,![pw612,pw613,pw614,pw615]⟩

private def gap78Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw104.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap79Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw104.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw616 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_101010010 : Fin 3 → ℚ := ![(27453/1048576:ℚ), (392931/2097152:ℚ), (-3327433/4194304:ℚ)]

private def mixed_101010010 : ℚ := (639/65536:ℚ)

private def form_101010010 : CornerBilinear := cornerBilinearOf 2 shift_101010010 mixed_101010010

private theorem check_101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010010) (cross:=mixed_101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010010) (ps:=profiles) box_101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt112 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw616,pw97,pw79] (by decide +kernel) (gx:=gap78Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel) hx hy)

private def box_101010011 : RayRectangle := box_10101001.half false true

private def box_1010100110 : RayRectangle := box_101010011.half true false

private def pw617 := cornerPower qLo qHi (32389139/33554432:ℚ) (9455185458195,9455185458202) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (26097683/33554432:ℚ) (6714359771211,6714359771232) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (28428269/33554432:ℚ) (7689242036286,7689242036303) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw607,pw607,![pw617,pw618,pw619,pw617]⟩

private def pw620 := cornerPower qLo qHi (16709375/16777216:ℚ) (9935985683997,9935985684000) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (13563647/16777216:ℚ) (7139029001695,7139029001714) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (14747905/16777216:ℚ) (8151896175800,8151896175814) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (15660799/16777216:ℚ) (8966029070197,8966029070207) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw596,pw607,![pw620,pw621,pw622,pw623]⟩

private def gap80Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw54.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap81Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw54.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100110 : Fin 3 → ℚ := ![(12635/524288:ℚ), (100715/524288:ℚ), (-6619939/8388608:ℚ)]

private def mixed_1010100110 : ℚ := (485/65536:ℚ)

private def form_1010100110 : CornerBilinear := cornerBilinearOf 2 shift_1010100110 mixed_1010100110

private theorem check_1010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100110) (cross:=mixed_1010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100110) (ps:=profiles) box_1010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt141 pt138 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw97,pw67,pw110] (by decide +kernel) (gx:=gap80Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_1010100111 : RayRectangle := box_101010011.half true true

private def box_10101001110 : RayRectangle := box_1010100111.half false false

private def box_101010011100 : RayRectangle := box_10101001110.half true false

private def pw624 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (32811769/33554432:ℚ) (9651476870926,9651476870931) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (25471737/33554432:ℚ) (6460910586128,6460910586150) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (28005639/33554432:ℚ) (7508850566485,7508850566502) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (31763193/33554432:ℚ) (9167208276469,9167208276478) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw607,pw624,![pw625,pw626,pw627,pw628]⟩

private def pw629 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (32903937/33554432:ℚ) (9694481955461,9694481955466) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (26612481/33554432:ℚ) (6925489883512,6925489883532) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (28962047/33554432:ℚ) (7919325366081,7919325366096) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (31855361/33554432:ℚ) (9209405160450,9209405160458) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw629,pw607,![pw630,pw631,pw632,pw633]⟩

private def pw634 := cornerPower qLo qHi (16663201/16777216:ℚ) (9892503038886,9892503038889) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (12993185/16777216:ℚ) (6669025661359,6669025661380) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (14269791/16777216:ℚ) (7737016388717,7737016388733) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (15614625/16777216:ℚ) (8924166307064,8924166307074) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw629,pw624,![pw634,pw635,pw636,pw637]⟩

private def gap82Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw54.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap83Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw43.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010011100 : Fin 3 → ℚ := ![(3445/131072:ℚ), (12171/65536:ℚ), (-13327095/16777216:ℚ)]

private def mixed_101010011100 : ℚ := (165/16384:ℚ)

private def form_101010011100 : CornerBilinear := cornerBilinearOf 2 shift_101010011100 mixed_101010011100

private theorem check_101010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010011100) (cross:=mixed_101010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010011100) (ps:=profiles) box_101010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt143 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw54,pw97,pw71] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_101010011101 : RayRectangle := box_10101001110.half true true

private def box_1010100111010 : RayRectangle := box_101010011101.half false false

private def pw638 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (33069083/33554432:ℚ) (9771714512949,9771714512953) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (25729051/33554432:ℚ) (6564662730529,6564662730550) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (28272613/33554432:ℚ) (7622619465735,7622619465752) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (31496219/33554432:ℚ) (9045384881961,9045384881970) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw638,pw624,![pw639,pw640,pw641,pw642]⟩

private def pw643 := cornerPower qLo qHi (16746561/16777216:ℚ) (9971055356735,9971055356738) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (12552257/16777216:ℚ) (6313901153794,6313901153817) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (13924287/16777216:ℚ) (7442213962147,7442213962165) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (15435841/16777216:ℚ) (8762758480072,8762758480083) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw638,pw188,![pw643,pw644,pw645,pw646]⟩

private def gap84Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (53/64:ℚ) pw54.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((53/64:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap85Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw104.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100111010 : Fin 3 → ℚ := ![(7255/262144:ℚ), (23777/131072:ℚ), (-13383725/16777216:ℚ)]

private def mixed_1010100111010 : ℚ := (97/8192:ℚ)

private def form_1010100111010 : CornerBilinear := cornerBilinearOf 2 shift_1010100111010 mixed_1010100111010

private theorem check_1010100111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100111010) (cross:=mixed_1010100111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100111010) (ps:=profiles) box_1010100111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt140 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw43,pw616,pw71] (by decide +kernel) (gx:=gap84Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_1010100111011 : RayRectangle := box_101010011101.half false true

private theorem check_1010100111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010100111011) (main:=2) ![(775449/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(801257/1048576:ℚ), (709335/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011101 :=
  adaptiveCornerCheck_split box_101010011101 false check_1010100111010 check_1010100111011

private theorem check_10101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001110 :=
  adaptiveCornerCheck_split box_10101001110 true check_101010011100 check_101010011101

private def box_10101001111 : RayRectangle := box_1010100111.half false true

private def box_101010011110 : RayRectangle := box_10101001111.half true false

private def box_1010100111100 : RayRectangle := box_101010011110.half false false

private def box_10101001111000 : RayRectangle := box_1010100111100.half true false

private def pw647 := cornerPower qLo qHi (51/64:ℚ) (6977617654195,6977617654214) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (33114987/33554432:ℚ) (9793222233974,9793222233978) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (26299243/33554432:ℚ) (6796736564844,6796736564864) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (28750997/33554432:ℚ) (7828053753686,7828053753702) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (31542123/33554432:ℚ) (9066288583888,9066288583897) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw629,pw647,![pw648,pw649,pw650,pw651]⟩

private def pw652 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (16580671/16777216:ℚ) (9814958970256,9814958970261) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (13434943/16777216:ℚ) (7031959660981,7031959661001) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (14614465/16777216:ℚ) (8035300874151,8035300874166) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (15794239/16777216:ℚ) (9087415727890,9087415727899) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw652,pw607,![pw653,pw654,pw655,pw656]⟩

private def pw657 := cornerPower qLo qHi (33372353/33554432:ℚ) (9914130562506,9914130562509) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (26556609/33554432:ℚ) (6902458951986,6902458952006) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (29017919/33554432:ℚ) (7943553337517,7943553337533) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (31275201/33554432:ℚ) (8944987561142,8944987561152) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw652,pw647,![pw657,pw658,pw659,pw660]⟩

private def gap86Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (55/64:ℚ) pw616.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw616 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw661 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def gap87Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-51/64:ℚ) pw661.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-51/64:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw661 (B:=(51/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101001111000 : Fin 3 → ℚ := ![(6767/262144:ℚ), (12247/65536:ℚ), (-13310963/16777216:ℚ)]

private def mixed_10101001111000 : ℚ := (39/4096:ℚ)

private def form_10101001111000 : CornerBilinear := cornerBilinearOf 2 shift_10101001111000 mixed_10101001111000

private theorem check_10101001111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001111000) (cross:=mixed_10101001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001111000) (ps:=profiles) box_10101001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt148 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw54,pw97,pw71] (by decide +kernel) (gx:=gap86Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_10101001111001 : RayRectangle := box_1010100111100.half true true

private theorem check_10101001111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101001111001) (main:=2) ![(798991/1048576:ℚ), (706421/1048576:ℚ), (1:ℚ)] ![(412439/524288:ℚ), (731927/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010100111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111100 :=
  adaptiveCornerCheck_split box_1010100111100 true check_10101001111000 check_10101001111001

private def box_1010100111101 : RayRectangle := box_101010011110.half false true

private theorem check_1010100111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010100111101) (main:=2) ![(205699/262144:ℚ), (706421/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011110 :=
  adaptiveCornerCheck_split box_101010011110 false check_1010100111100 check_1010100111101

private def box_101010011111 : RayRectangle := box_10101001111.half true true

private theorem check_101010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101010011111) (main:=2) ![(798991/1048576:ℚ), (165439/262144:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (709335/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111 :=
  adaptiveCornerCheck_split box_10101001111 true check_101010011110 check_101010011111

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

private def pw662 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (31743569/33554432:ℚ) (9158233141664,9158233141672) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (29646417/33554432:ℚ) (8217967058183,8217967058197) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (31170991/33554432:ℚ) (8897793823684,8897793823694) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (33840721/33554432:ℚ) (10135567288327,10135567288331) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw596,pw662,![pw663,pw664,pw665,pw666]⟩

private def pw667 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw662,pw0,![pw667,pw667,pw668,pw669]⟩

private def pw670 := cornerPower qLo qHi (16386977/16777216:ℚ) (9633853021028,9633853021034) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (15338401/16777216:ℚ) (8675247303077,8675247303088) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (16118879/16777216:ℚ) (9385238869953,9385238869960) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw662,pw662,![pw670,pw671,pw672,pw670]⟩

private def gap88Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw97.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap89Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw87.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101000 : Fin 3 → ℚ := ![(9733/524288:ℚ), (217935/1048576:ℚ), (-6500289/8388608:ℚ)]

private def mixed_1010101000 : ℚ := (85/65536:ℚ)

private def form_1010101000 : CornerBilinear := cornerBilinearOf 2 shift_1010101000 mixed_1010101000

private theorem check_1010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101000) (cross:=mixed_1010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101000) (ps:=profiles) box_1010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt151 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw71,pw137,pw79] (by decide +kernel) (gx:=gap88Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_1010101001 : RayRectangle := box_101010100.half true true

private def box_10101010010 : RayRectangle := box_1010101001.half false false

private def pw673 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (32258761/33554432:ℚ) (9394931989393,9394931989400) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (30161609/33554432:ℚ) (8445464667550,8445464667563) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (31704375/33554432:ℚ) (9140317282910,9140317282919) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (33307337/33554432:ℚ) (9883534929701,9883534929705) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw673,pw662,![pw674,pw675,pw676,pw677]⟩

private def pw678 := cornerPower qLo qHi (8273363/8388608:ℚ) (9783130117152,9783130117157) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (7224787/8388608:ℚ) (7892082949547,7892082949562) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (7717421/8388608:ℚ) (8761859630939,8761859630950) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (8011219/8388608:ℚ) (9296394501956,9296394501963) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw673,pw596,![pw678,pw679,pw680,pw681]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw97.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap91Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw97.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010010 : Fin 3 → ℚ := ![(5553/262144:ℚ), (209999/1048576:ℚ), (-819977/1048576:ℚ)]

private def mixed_10101010010 : ℚ := (67/16384:ℚ)

private def form_10101010010 : CornerBilinear := cornerBilinearOf 2 shift_10101010010 mixed_10101010010

private theorem check_10101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010010) (cross:=mixed_10101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010010) (ps:=profiles) box_10101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt138 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw67,pw71,pw110] (by decide +kernel) (gx:=gap90Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private def box_10101010011 : RayRectangle := box_1010101001.half false true

private def box_101010100110 : RayRectangle := box_10101010011.half true false

private def pw682 := cornerPower qLo qHi (32675437/33554432:ℚ) (9587994589785,9587994589791) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (29529709/33554432:ℚ) (8166750405272,8166750405286) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (31287699/33554432:ℚ) (8950653735022,8950653735031) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw673,pw673,![pw682,pw683,pw684,pw682]⟩

private def pw685 := cornerPower qLo qHi (2074411/2097152:ℚ) (9828676489445,9828676489449) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (1877803/2097152:ℚ) (8393704750740,8393704750753) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (1988821/2097152:ℚ) (9193727726367,9193727726375) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (2008875/2097152:ℚ) (9341092303269,9341092303276) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw662,pw673,![pw685,pw686,pw687,pw688]⟩

private def gap92Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw67.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap93Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw67.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100110 : Fin 3 → ℚ := ![(10715/524288:ℚ), (53023/262144:ℚ), (-818013/1048576:ℚ)]

private def mixed_101010100110 : ℚ := (27/8192:ℚ)

private def form_101010100110 : CornerBilinear := cornerBilinearOf 2 shift_101010100110 mixed_101010100110

private theorem check_101010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100110) (cross:=mixed_101010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100110) (ps:=profiles) box_101010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt156 pt153 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw87,pw71,pw137] (by decide +kernel) (gx:=gap92Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

private def box_101010100111 : RayRectangle := box_10101010011.half true true

private def box_1010101001110 : RayRectangle := box_101010100111.half false false

private def pw689 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (16466503/16777216:ℚ) (9708060024589,9708060024594) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (14893639/16777216:ℚ) (8279940363567,8279940363581) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (15777209/16777216:ℚ) (9071890487732,9071890487741) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (16204359/16777216:ℚ) (9464246057353,9464246057359) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw689,pw673,![pw690,pw691,pw692,pw693]⟩

private def pw694 := cornerPower qLo qHi (33350983/33554432:ℚ) (9904070284901,9904070284904) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (29156679/33554432:ℚ) (8003842384308,8003842384323) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (31136441/33554432:ℚ) (8882167459751,8882167459761) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (31778119/33554432:ℚ) (9174036929649,9174036929657) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw689,pw596,![pw694,pw695,pw696,pw697]⟩

private def gap94Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw67.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap95Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw97.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101001110 : Fin 3 → ℚ := ![(5677/262144:ℚ), (104069/524288:ℚ), (-6572785/8388608:ℚ)]

private def mixed_1010101001110 : ℚ := (19/4096:ℚ)

private def form_1010101001110 : CornerBilinear := cornerBilinearOf 2 shift_1010101001110 mixed_1010101001110

private theorem check_1010101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101001110) (cross:=mixed_1010101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101001110) (ps:=profiles) box_1010101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt156 pt155 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw67,pw71,pw137] (by decide +kernel) (gx:=gap94Cap) (gy:=gap95Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) hp (by decide +kernel) hx hy)

private def box_1010101001111 : RayRectangle := box_101010100111.half false true

private def box_10101010011110 : RayRectangle := box_1010101001111.half true false

private def pw698 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (33141827/33554432:ℚ) (9805805849877,9805805849881) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (29471811/33554432:ℚ) (8141386070314,8141386070328) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (31345597/33554432:ℚ) (8976920017935,8976920017945) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (32093251/33554432:ℚ) (9318647451905,9318647451913) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw689,pw698,![pw699,pw700,pw701,pw702]⟩

private def pw703 := cornerPower qLo qHi (8349845/8388608:ℚ) (9926859363182,9926859363185) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (7432341/8388608:ℚ) (8254439678845,8254439678859) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (7903083/8388608:ℚ) (9098294698472,9098294698481) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (7956629/8388608:ℚ) (9196191488069,9196191488077) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw662,pw698,![pw703,pw704,pw705,pw706]⟩

private def pw707 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap96Cap : ℚ := cornerBlendUpper qHi (59/64:ℚ) (15/16:ℚ) pw707.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw707 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw708 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def gap97Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-57/64:ℚ) pw708.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-57/64:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw708 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010011110 : Fin 3 → ℚ := ![(695/32768:ℚ), (1635/8192:ℚ), (-1641119/2097152:ℚ)]

private def mixed_10101010011110 : ℚ := (17/4096:ℚ)

private def form_10101010011110 : CornerBilinear := cornerBilinearOf 2 shift_10101010011110 mixed_10101010011110

private theorem check_10101010011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010011110) (cross:=mixed_10101010011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010011110) (ps:=profiles) box_10101010011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt160 pt157 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw67,pw71,pw71] (by decide +kernel) (gx:=gap96Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_10101010011111 : RayRectangle := box_1010101001111.half true true

private theorem check_10101010011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101010011111) (main:=2) ![(28769/32768:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (109109/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001111 :=
  adaptiveCornerCheck_split box_1010101001111 true check_10101010011110 check_10101010011111

private theorem check_101010100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100111 :=
  adaptiveCornerCheck_split box_101010100111 false check_1010101001110 check_1010101001111

private theorem check_10101010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010011 :=
  adaptiveCornerCheck_split box_10101010011 true check_101010100110 check_101010100111

private theorem check_1010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001 :=
  adaptiveCornerCheck_split box_1010101001 false check_10101010010 check_10101010011

private theorem check_101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100 :=
  adaptiveCornerCheck_split box_101010100 true check_1010101000 check_1010101001

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def box_10101010100 : RayRectangle := box_1010101010.half false false

private def pw709 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw709,pw0,![pw710,pw710,pw711,pw712]⟩

private def pw713 := cornerPower qLo qHi (8322287/8388608:ℚ) (9874981686375,9874981686379) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (7797999/8388608:ℚ) (8907298973921,8907298973931) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (8192785/8388608:ℚ) (9632542019028,9632542019033) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (8060143/8388608:ℚ) (9386537348180,9386537348187) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw709,pw662,![pw713,pw714,pw715,pw716]⟩

private def gap98Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw87.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010100 : Fin 3 → ℚ := ![(2431/131072:ℚ), (108975/524288:ℚ), (-3250077/4194304:ℚ)]

private def mixed_10101010100 : ℚ := (21/16384:ℚ)

private def form_10101010100 : CornerBilinear := cornerBilinearOf 2 shift_10101010100 mixed_10101010100

private theorem check_10101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010100) (cross:=mixed_10101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010100) (ps:=profiles) box_10101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt153 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw71,pw110,pw110] (by decide +kernel) (gx:=gap98Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def box_101010101010 : RayRectangle := box_10101010101.half true false

private def pw717 := cornerPower qLo qHi (32873855/33554432:ℚ) (9680438102274,9680438102280) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (31825279/33554432:ℚ) (9195624984487,9195624984495) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (33186433/33554432:ℚ) (9826732032552,9826732032556) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw709,pw709,![pw717,pw718,pw719,pw717]⟩

private def pw720 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw720,pw720,pw721,pw720]⟩

private def pw722 := cornerPower qLo qHi (33389081/33554432:ℚ) (9922008172541,9922008172545) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (32340505/33554432:ℚ) (9432692901850,9432692901857) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (33719783/33554432:ℚ) (10078216971986,10078216971990) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw0,pw709,![pw722,pw723,pw724,pw723]⟩

private def gap99Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw71.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap100Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw71.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010101010 : Fin 3 → ℚ := ![(9341/524288:ℚ), (54989/262144:ℚ), (-12968243/16777216:ℚ)]

private def mixed_101010101010 : ℚ := (9/16384:ℚ)

private def form_101010101010 : CornerBilinear := cornerBilinearOf 2 shift_101010101010 mixed_101010101010

private theorem check_101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101010) (cross:=mixed_101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101010) (ps:=profiles) box_101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt164 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw137,pw110,pw137] (by decide +kernel) (gx:=gap99Cap) (gy:=gap100Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) hp (by decide +kernel) hx hy)

private def box_101010101011 : RayRectangle := box_10101010101.half true true

private def box_1010101010110 : RayRectangle := box_101010101011.half false false

private def pw725 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (8282867/8388608:ℚ) (9800948448828,9800948448832) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (8020723/8388608:ℚ) (9313880563452,9313880563459) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (8363277/8388608:ℚ) (9952181326337,9952181326340) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (8151795/8388608:ℚ) (9556269192993,9556269192999) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw725,pw709,![pw726,pw727,pw728,pw729]⟩

private def pw730 := cornerPower qLo qHi (16773373/16777216:ℚ) (9996369717832,9996369717835) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (15724797/16777216:ℚ) (9024171087844,9024171087853) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (16518915/16777216:ℚ) (9757081315181,9757081315185) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (15986941/16777216:ℚ) (9263772170491,9263772170499) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw725,pw662,![pw730,pw731,pw732,pw733]⟩

private def gap101Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw71.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap102Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw87.cert.values.hi

private theorem gap102 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap102Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101010110 : Fin 3 → ℚ := ![(1249/65536:ℚ), (108065/524288:ℚ), (-6513773/8388608:ℚ)]

private def mixed_1010101010110 : ℚ := (15/8192:ℚ)

private def form_1010101010110 : CornerBilinear := cornerBilinearOf 2 shift_1010101010110 mixed_1010101010110

private theorem check_1010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101010110) (cross:=mixed_1010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101010110) (ps:=profiles) box_1010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt163 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw71,pw137,pw137] (by decide +kernel) (gx:=gap101Cap) (gy:=gap102Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) hp (by decide +kernel) hx hy)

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

private def pw734 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (33031551/33554432:ℚ) (9754142354728,9754142354732) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (30934399/33554432:ℚ) (8790990549959,8790990549970) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (32504449/33554432:ℚ) (9508593711491,9508593711497) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (32507263/33554432:ℚ) (9509898462266,9509898462272) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw734,pw662,![pw735,pw736,pw737,pw738]⟩

private def pw739 := cornerPower qLo qHi (33448147/33554432:ℚ) (9949842213414,9949842213418) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (30302419/33554432:ℚ) (8508041525995,8508041526008) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (32087853/33554432:ℚ) (9316163348474,9316163348482) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (31875283/33554432:ℚ) (9218535362756,9218535362764) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw734,pw673,![pw739,pw740,pw741,pw742]⟩

private def gap103Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw87.cert.values.hi

private theorem gap103 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap103Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101011000 : Fin 3 → ℚ := ![(5327/262144:ℚ), (53053/262144:ℚ), (-6543189/8388608:ℚ)]

private def mixed_1010101011000 : ℚ := (13/4096:ℚ)

private def form_1010101011000 : CornerBilinear := cornerBilinearOf 2 shift_1010101011000 mixed_1010101011000

private theorem check_1010101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101011000) (cross:=mixed_1010101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101011000) (ps:=profiles) box_1010101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt157 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw87,pw71,pw137] (by decide +kernel) (gx:=gap103Cap) (gy:=gap93Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) hp (by decide +kernel) hx hy)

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

private def pw743 := cornerPower qLo qHi (16498935/16777216:ℚ) (9738383141423,9738383141428) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (13877495/16777216:ℚ) (7402614205133,7402614205151) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (14958345/16777216:ℚ) (8337027874270,8337027874283) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (15974647/16777216:ℚ) (9252483650891,9252483650899) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw596,pw629,![pw743,pw744,pw745,pw746]⟩

private def pw747 := cornerPower qLo qHi (33512825/33554432:ℚ) (9980353828060,9980353828064) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (28269945/33554432:ℚ) (7621479396777,7621479396794) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (30450311/33554432:ℚ) (8573949059082,8573949059094) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (31415673/33554432:ℚ) (9008749010791,9008749010800) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw673,pw629,![pw747,pw748,pw749,pw750]⟩

private def gap104Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw616.cert.values.hi

private theorem gap104 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap104Cap:ℝ) :=
  momentBlendGap_rational_separated pw616 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010110000 : Fin 3 → ℚ := ![(6057/262144:ℚ), (12741/65536:ℚ), (-6602817/8388608:ℚ)]

private def mixed_101010110000 : ℚ := (103/16384:ℚ)

private def form_101010110000 : CornerBilinear := cornerBilinearOf 2 shift_101010110000 mixed_101010110000

private theorem check_101010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010110000) (cross:=mixed_101010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010110000) (ps:=profiles) box_101010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt171 pt155 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw97,pw87,pw137] (by decide +kernel) (gx:=gap90Cap) (gy:=gap104Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) hp (by decide +kernel) hx hy)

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

private def box_1010110 : RayRectangle := box_101011.half false false

private def box_10101100 : RayRectangle := box_1010110.half true false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def box_10101100000 : RayRectangle := box_1010110000.half false false

private def box_101011000000 : RayRectangle := box_10101100000.half true false

private def pw751 := cornerPower qLo qHi (32633257/33554432:ℚ) (9568385026977,9568385026983) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (23196073/33554432:ℚ) (5570245856071,5570245856095) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (26086999/33554432:ℚ) (6710003614249,6710003614270) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (31584681/33554432:ℚ) (9085684492924,9085684492933) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw188,pw562,![pw751,pw752,pw753,pw754]⟩

private def pw755 := cornerPower qLo qHi (16360747/16777216:ℚ) (9609423495020,9609423495025) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (12166443/16777216:ℚ) (6009087736973,6009087736997) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (13523669/16777216:ℚ) (7105707235243,7105707235262) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (15836459/16777216:ℚ) (9125947430699,9125947430707) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw624,pw188,![pw755,pw756,pw757,pw758]⟩

private def pw759 := cornerPower qLo qHi (33147397/33554432:ℚ) (9808418025534,9808418025539) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (23710213/33554432:ℚ) (5767196834806,5767196834830) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (26621435/33554432:ℚ) (6929183433238,6929183433258) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (31050245/33554432:ℚ) (8843226722286,8843226722296) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw624,pw562,![pw759,pw760,pw761,pw762]⟩

private def gap105Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw104.cert.values.hi

private theorem gap105 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap105Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap106Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw18.cert.values.hi

private theorem gap106 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap106Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000000 : Fin 3 → ℚ := ![(3917/131072:ℚ), (92385/524288:ℚ), (-6725225/8388608:ℚ)]

private def mixed_101011000000 : ℚ := (15/1024:ℚ)

private def form_101011000000 : CornerBilinear := cornerBilinearOf 2 shift_101011000000 mixed_101011000000

private theorem check_101011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000000) (cross:=mixed_101011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000000) (ps:=profiles) box_101011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt173 pt174 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw104,pw54,pw71] (by decide +kernel) (gx:=gap105Cap) (gy:=gap106Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) hp (by decide +kernel) hx hy)

private def box_101011000001 : RayRectangle := box_10101100000.half true true

private def box_1010110000010 : RayRectangle := box_101011000001.half false false

private def pw763 := cornerPower qLo qHi (49/64:ℚ) (6548922897766,6548922897788) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (16445161/16777216:ℚ) (9688124829553,9688124829558) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (11726569/16777216:ℚ) (5668403725282,5668403725307) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (13177111/16777216:ℚ) (6819270570715,6819270570736) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (15658729/16777216:ℚ) (8964150796946,8964150796955) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw763,pw562,![pw764,pw765,pw766,pw767]⟩

private def pw768 := cornerPower qLo qHi (16658979/16777216:ℚ) (9888530640531,9888530640535) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (11416099/16777216:ℚ) (5432388624220,5432388624246) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (12963293/16777216:ℚ) (6644724428210,6644724428231) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (15348259/16777216:ℚ) (8684086060288,8684086060299) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw763,pw546,![pw768,pw769,pw770,pw771]⟩

private def gap107Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (49/64:ℚ) pw104.cert.values.hi

private theorem gap107 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((49/64:ℚ):ℝ) (gap107Cap:ℝ) :=
  momentBlendGap_rational_separated pw104 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap108Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw527.cert.values.hi

private theorem gap108 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap108Cap:ℝ) :=
  momentBlendGap_rational_separated pw527 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000010 : Fin 3 → ℚ := ![(2069/65536:ℚ), (89841/524288:ℚ), (-6754601/8388608:ℚ)]

private def mixed_1010110000010 : ℚ := (139/8192:ℚ)

private def form_1010110000010 : CornerBilinear := cornerBilinearOf 2 shift_1010110000010 mixed_1010110000010

private theorem check_1010110000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000010) (cross:=mixed_1010110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000010) (ps:=profiles) box_1010110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt173 pt127 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw18,pw54,pw71] (by decide +kernel) (gx:=gap107Cap) (gy:=gap108Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap108) hp (by decide +kernel) hx hy)

private def box_1010110000011 : RayRectangle := box_101011000001.half false true

private theorem check_1010110000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000011 :=
  adaptiveCornerCheck_omitted (r:=box_1010110000011) (main:=2) ![⟨(6655154858678,6655154858699),
    (8553695213410,8553695213437),
    (8655380965571,8655380965596)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9440428223900,9440428223913),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000001 :=
  adaptiveCornerCheck_split box_101011000001 false check_1010110000010 check_1010110000011

private theorem check_10101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100000 :=
  adaptiveCornerCheck_split box_10101100000 true check_101011000000 check_101011000001

private def box_10101100001 : RayRectangle := box_1010110000.half false true

private def box_101011000010 : RayRectangle := box_10101100001.half true false

private def box_1010110000100 : RayRectangle := box_101011000010.half false false

private def pw772 := cornerPower qLo qHi (4122337/4194304:ℚ) (9729415900392,9729415900397) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (3073761/4194304:ℚ) (6110070415495,6110070415518) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (3414303/4194304:ℚ) (7217240318552,7217240318571) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (3925729/4194304:ℚ) (9004276652905,9004276652915) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw647,pw188,![pw772,pw773,pw774,pw775]⟩

private def pw776 := cornerPower qLo qHi (16702241/16777216:ℚ) (9929262908487,9929262908491) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (11983649/16777216:ℚ) (5866622407572,5866622407596) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (13444319/16777216:ℚ) (7039739413146,7039739413165) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (15391521/16777216:ℚ) (8722914356640,8722914356651) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw647,pw562,![pw776,pw777,pw778,pw779]⟩

private def gap109Cap : ℚ := cornerBlendUpper qHi (25/32:ℚ) (51/64:ℚ) pw43.cert.values.hi

private theorem gap109 : MomentBlendGap criticalQ ((25/32:ℚ):ℝ) ((51/64:ℚ):ℝ) (gap109Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000100 : Fin 3 → ℚ := ![(3875/131072:ℚ), (92535/524288:ℚ), (-6723125/8388608:ℚ)]

private def mixed_1010110000100 : ℚ := (117/8192:ℚ)

private def form_1010110000100 : CornerBilinear := cornerBilinearOf 2 shift_1010110000100 mixed_1010110000100

private theorem check_1010110000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000100) (cross:=mixed_1010110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000100) (ps:=profiles) box_1010110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt174 pt175 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw104,pw616,pw71] (by decide +kernel) (gx:=gap109Cap) (gy:=gap106Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap109) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) hp (by decide +kernel) hx hy)

private def box_1010110000101 : RayRectangle := box_101011000010.half false true

private theorem check_1010110000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010110000101) (main:=2) ![(364581/524288:ℚ), (618193/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000010 :=
  adaptiveCornerCheck_split box_101011000010 false check_1010110000100 check_1010110000101

private def box_101011000011 : RayRectangle := box_10101100001.half true true

private theorem check_101011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011000011) (main:=2) ![(706421/1048576:ℚ), (575753/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (310803/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100001 :=
  adaptiveCornerCheck_split box_10101100001 true check_101011000010 check_101011000011

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_split box_1010110000 false check_10101100000 check_10101100001

private def box_1010110001 : RayRectangle := box_101011000.half true true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010110001) (main:=2) ![(165439/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(188695/262144:ℚ), (18105/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101011001) (main:=2) ![(188043/262144:ℚ), (494319/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101101) (main:=2) ![(165439/262144:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (15569/32768:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010111) (main:=2) ![(423431/524288:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(1:ℚ), (664937/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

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

private def pw780 := cornerPower qLo qHi (16236935/16777216:ℚ) (9494419587667,9494419587674) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (6799751/16777216:ℚ) (2389654383523,2389654383549) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (8928889/16777216:ℚ) (3679960473552,3679960473579) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (15188359/16777216:ℚ) (8541129143352,8541129143364) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw7,pw414,![pw780,pw781,pw782,pw783]⟩

private def pw784 := cornerPower qLo qHi (33490319/33554432:ℚ) (9969732791951,9969732791954) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (14615951/33554432:ℚ) (2678865291550,2678865291577) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (18938481/33554432:ℚ) (4039129596099,4039129596127) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (29296015/33554432:ℚ) (8064550814796,8064550814811) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw511,pw414,![pw784,pw785,pw786,pw787]⟩

private def gap110Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw437.cert.values.hi

private theorem gap110 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap110Cap:ℝ) :=
  momentBlendGap_rational_separated pw437 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000000 : Fin 3 → ℚ := ![(55997/1048576:ℚ), (126879/1048576:ℚ), (-14016941/16777216:ℚ)]

private def mixed_1011000000 : ℚ := (1705/32768:ℚ)

private def form_1011000000 : CornerBilinear := cornerBilinearOf 2 shift_1011000000 mixed_1011000000

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000000) (cross:=mixed_1011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000000) (ps:=profiles) box_1011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt180 pt117 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw16,pw98,pw71] (by decide +kernel) (gx:=gap58Cap) (gy:=gap110Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap110) hp (by decide +kernel) hx hy)

private def box_1011000001 : RayRectangle := box_101100000.half true true

private def box_10110000010 : RayRectangle := box_1011000001.half false false

private def box_101100000100 : RayRectangle := box_10110000010.half true false

private def pw788 := cornerPower qLo qHi (32924989/33554432:ℚ) (9704314600227,9704314600232) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (13002045/33554432:ℚ) (2225411614948,2225411614974) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (17406659/33554432:ℚ) (3533711203792,3533711203820) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (29779261/33554432:ℚ) (8276408588182,8276408588195) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw7,pw428,![pw788,pw789,pw790,pw791]⟩

private def pw792 := cornerPower qLo qHi (16490961/16777216:ℚ) (9730924413433,9730924413438) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (7053777/16777216:ℚ) (2532686940596,2532686940622) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (9199151/16777216:ℚ) (3858059589736,3858059589764) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (14918097/16777216:ℚ) (8301501657241,8301501657254) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw537,pw414,![pw792,pw793,pw794,pw795]⟩

private def pw796 := cornerPower qLo qHi (33432031/33554432:ℚ) (9942244915269,9942244915272) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (13509087/33554432:ℚ) (2364522475381,2364522475407) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (17948193/33554432:ℚ) (3709534973668,3709534973696) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (29237727/33554432:ℚ) (8039134246767,8039134246782) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw537,pw428,![pw796,pw797,pw798,pw799]⟩

private def gap111Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (17/32:ℚ) pw16.cert.values.hi

private theorem gap111 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap111Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap112Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw44.cert.values.hi

private theorem gap112 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap112Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100000100 : Fin 3 → ℚ := ![(3797/65536:ℚ), (57009/524288:ℚ), (-440929/524288:ℚ)]

private def mixed_101100000100 : ℚ := (505/8192:ℚ)

private def form_101100000100 : CornerBilinear := cornerBilinearOf 2 shift_101100000100 mixed_101100000100

private theorem check_101100000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000100) (cross:=mixed_101100000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000100) (ps:=profiles) box_101100000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt180 pt182 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw437,pw408,pw67] (by decide +kernel) (gx:=gap111Cap) (gy:=gap112Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap111) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap112) hp (by decide +kernel) hx hy)

private def box_101100000101 : RayRectangle := box_10110000010.half true true

private theorem check_101100000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100000101) (main:=2) ![(345901/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(192587/524288:ℚ), (125939/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000010 :=
  adaptiveCornerCheck_split box_10110000010 true check_101100000100 check_101100000101

private def box_10110000011 : RayRectangle := box_1011000001.half false true

private theorem check_10110000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10110000011) (main:=2) ![(190567/524288:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(421659/1048576:ℚ), (283237/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_split box_1011000001 false check_10110000010 check_10110000011

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private def box_1011000010 : RayRectangle := box_101100001.half true false

private def box_10110000100 : RayRectangle := box_1011000010.half false false

private def box_101100001000 : RayRectangle := box_10110000100.half true false

private def box_1011000010000 : RayRectangle := box_101100001000.half false false

private def pw800 := cornerPower qLo qHi (8260907/8388608:ℚ) (9759795428046,9759795428051) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (3804459/8388608:ℚ) (2855805624602,2855805624630) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (4846293/8388608:ℚ) (4191165073028,4191165073056) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (7474475/8388608:ℚ) (8328730060390,8328730060404) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw511,pw443,![pw800,pw801,pw802,pw803]⟩

private def pw804 := cornerPower qLo qHi (37/64:ℚ) (4195786660534,4195786660562) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (8213607/8388608:ℚ) (9671372554911,9671372554917) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (4019303/8388608:ℚ) (3115605235279,3115605235306) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (5024665/8388608:ℚ) (4438279286939,4438279286966) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (7558247/8388608:ℚ) (8477164641017,8477164641030) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw804,pw7,![pw805,pw806,pw807,pw808]⟩

private def pw809 := cornerPower qLo qHi (33298365/33554432:ℚ) (9879315571193,9879315571197) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (15472573/33554432:ℚ) (2931943892392,2931943892419) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (19654723/33554432:ℚ) (4283908759121,4283908759149) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (29628349/33554432:ℚ) (8210030287564,8210030287578) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw804,pw443,![pw809,pw810,pw811,pw812]⟩

private def gap113Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (37/64:ℚ) pw408.cert.values.hi

private theorem gap113 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((37/64:ℚ):ℝ) (gap113Cap:ℝ) :=
  momentBlendGap_rational_separated pw408 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap114Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-15/32:ℚ) pw80.cert.values.hi

private theorem gap114 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap114Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011000010000 : Fin 3 → ℚ := ![(3273/65536:ℚ), (8291/65536:ℚ), (-436415/524288:ℚ)]

private def mixed_1011000010000 : ℚ := (379/8192:ℚ)

private def form_1011000010000 : CornerBilinear := cornerBilinearOf 2 shift_1011000010000 mixed_1011000010000

private theorem check_1011000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000010000) (cross:=mixed_1011000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000010000) (ps:=profiles) box_1011000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt185 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw16,pw17,pw87] (by decide +kernel) (gx:=gap113Cap) (gy:=gap114Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap113) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap114) hp (by decide +kernel) hx hy)

private def box_1011000010001 : RayRectangle := box_101100001000.half false true

private theorem check_1011000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000010001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1011000010001) (main:=2) ![(436349/1048576:ℚ), (311965/1048576:ℚ), (1:ℚ)] ![(459345/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001000 :=
  adaptiveCornerCheck_split box_101100001000 false check_1011000010000 check_1011000010001

private def box_101100001001 : RayRectangle := box_10110000100.half true true

private theorem check_101100001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100001001) (main:=2) ![(208817/524288:ℚ), (4365/16384:ℚ), (1:ℚ)] ![(459345/1048576:ℚ), (157965/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10110000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000100 :=
  adaptiveCornerCheck_split box_10110000100 true check_101100001000 check_101100001001

private def box_10110000101 : RayRectangle := box_1011000010.half false true

private theorem check_10110000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10110000101) (main:=2) ![(455371/1048576:ℚ), (4365/16384:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000010 :=
  adaptiveCornerCheck_split box_1011000010 false check_10110000100 check_10110000101

private def box_1011000011 : RayRectangle := box_101100001.half true true

private theorem check_1011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1011000011) (main:=2) ![(208817/524288:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (283237/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_split box_101100001 true check_1011000010 check_1011000011

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 false check_101100000 check_101100001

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

private def pw813 := cornerPower qLo qHi (16324519/16777216:ℚ) (9575719909308,9575719909313) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (714841/16777216:ℚ) (67265494955,67265494960) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (452697/16777216:ℚ) (32608653809,32608653813) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (16062375/16777216:ℚ) (9333147837895,9333147837902) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw3,pw136,![pw813,pw814,pw815,pw816]⟩

private def pw817 := cornerPower qLo qHi (32707595/33554432:ℚ) (9602954857822,9602954857828) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (846837/33554432:ℚ) (29329797622,29329797626) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (1371125/33554432:ℚ) (62951432829,62951432835) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (32183307/33554432:ℚ) (9360126326531,9360126326538) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw136,pw3,![pw817,pw818,pw819,pw820]⟩

private def pw821 := cornerPower qLo qHi (32945271/33554432:ℚ) (9713791084189,9713791084194) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (1133449/33554432:ℚ) (46555258278,46555258283) (by decide +kernel)

private def pw823 := cornerPower qLo qHi (31896695/33554432:ℚ) (9228352150784,9228352150792) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw136,pw136,![pw821,pw822,pw822,pw823]⟩

private def gap115Cap : ℚ := 4*(pw162.cert.values.hi)

private theorem gap115 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap115Cap:ℝ) :=
  momentBlendGap_rational_uniform pw162 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000000 : Fin 3 → ℚ := ![(-9859/262144:ℚ), (24349/131072:ℚ), (-1957297/2097152:ℚ)]

private def mixed_11000000000000 : ℚ := (-12115/2048:ℚ)

private def form_11000000000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000 mixed_11000000000000

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000) (cross:=mixed_11000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000) (ps:=profiles) box_11000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt188 pt189 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw123,pw71] (by decide +kernel) (gx:=gap115Cap) (gy:=gap115Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap115) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap115) hp (by decide +kernel) hx hy)

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def pw824 := cornerPower qLo qHi (16651701/16777216:ℚ) (9881684293254,9881684293257) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (649803/16777216:ℚ) (57827035023,57827035028) (by decide +kernel)

private def pw826 := cornerPower qLo qHi (387659/16777216:ℚ) (25501948807,25501948811) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (15865269/16777216:ℚ) (9152275141270,9152275141279) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw136,pw122,![pw824,pw825,pw826,pw827]⟩

private def gap116Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw163.cert.values.hi

private theorem gap116 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap116Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001 : Fin 3 → ℚ := ![(60305/262144:ℚ), (-1593/262144:ℚ), (-15608085/16777216:ℚ)]

private def mixed_11000000000001 : ℚ := (-47197/2048:ℚ)

private def form_11000000000001 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001 mixed_11000000000001

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001) (cross:=mixed_11000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001) (ps:=profiles) box_11000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt188 pt29 pt190 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw123,pw71] (by decide +kernel) (gx:=gap115Cap) (gy:=gap116Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap115) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap116) hp (by decide +kernel) hx hy)

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def pw828 := cornerPower qLo qHi (33349547/33554432:ℚ) (9903394399545,9903394399549) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (729173/33554432:ℚ) (23138502475,23138502479) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (1253461/33554432:ℚ) (54606660312,54606660317) (by decide +kernel)

private def pw831 := cornerPower qLo qHi (31776683/33554432:ℚ) (9173379877275,9173379877283) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw122,pw136,![pw828,pw829,pw830,pw831]⟩

private def shift_11000000000010 : Fin 3 → ℚ := ![(16323/262144:ℚ), (182923/262144:ℚ), (-7842279/8388608:ℚ)]

private def mixed_11000000000010 : ℚ := (-158455/4096:ℚ)

private def form_11000000000010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010 mixed_11000000000010

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010) (cross:=mixed_11000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010) (ps:=profiles) box_11000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt189 pt190 pt55 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw123,pw71] (by decide +kernel) (gx:=gap116Cap) (gy:=gap115Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap116) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap115) hp (by decide +kernel) hx hy)

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def box_110000000000110 : RayRectangle := box_11000000000011.half false false

private def pw832 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (33115793/33554432:ℚ) (9793600030661,9793600030666) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (962927/33554432:ℚ) (35953380745,35953380749) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (1225071/33554432:ℚ) (52659402414,52659402419) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (31805073/33554432:ℚ) (9186373153081,9186373153089) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw832,pw136,![pw833,pw834,pw835,pw836]⟩

private def pw837 := cornerPower qLo qHi (16727779/16777216:ℚ) (9953336576892,9953336576895) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (573725/16777216:ℚ) (47470020827,47470020831) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (442653/16777216:ℚ) (31469415117,31469415121) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (15810275/16777216:ℚ) (9102043751752,9102043751761) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw832,pw122,![pw837,pw838,pw839,pw840]⟩

private def gap117Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw163.cert.values.hi

private theorem gap117 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap117Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000110 : Fin 3 → ℚ := ![(-7227/16384:ℚ), (-132719/262144:ℚ), (-3858037/4194304:ℚ)]

private def mixed_110000000000110 : ℚ := (9183/1024:ℚ)

private def form_110000000000110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000110 mixed_110000000000110

private theorem check_110000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000110) (cross:=mixed_110000000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000110) (ps:=profiles) box_110000000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt190 pt191 pt193 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw123,pw71] (by decide +kernel) (gx:=gap117Cap) (gy:=gap116Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap117) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap116) hp (by decide +kernel) hx hy)

private def box_110000000000111 : RayRectangle := box_11000000000011.half false true

private def box_1100000000001110 : RayRectangle := box_110000000000111.half true false

private def pw841 := cornerPower qLo qHi (16673257/16777216:ℚ) (9901966906552,9901966906555) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (497175/16777216:ℚ) (37830622213,37830622217) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (15886825/16777216:ℚ) (9171992162877,9171992162885) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw832,pw832,![pw841,pw842,pw842,pw843]⟩

private def pw844 := cornerPower qLo qHi (4185647/4194304:ℚ) (9967306292246,9967306292250) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (106961/4194304:ℚ) (29817151319,29817151323) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (139729/4194304:ℚ) (45542685389,45542685393) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (3956271/4194304:ℚ) (9115560218061,9115560218070) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw122,pw832,![pw844,pw845,pw846,pw847]⟩

private def pw848 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap118Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw848.cert.values.hi

private theorem gap118 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap118Cap:ℝ) :=
  momentBlendGap_rational_separated pw848 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001110 : Fin 3 → ℚ := ![(-146433/65536:ℚ), (-384925/131072:ℚ), (-14605321/16777216:ℚ)]

private def mixed_1100000000001110 : ℚ := (23773/256:ℚ)

private def form_1100000000001110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001110 mixed_1100000000001110

private theorem check_1100000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001110) (cross:=mixed_1100000000001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001110) (ps:=profiles) box_1100000000001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt193 pt195 pt192 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap118Cap) (gy:=gap117Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap118) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap117) hp (by decide +kernel) hx hy)

private def box_1100000000001111 : RayRectangle := box_110000000000111.half true true

private def box_11000000000011110 : RayRectangle := box_1100000000001111.half false false

private def pw849 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (16708359/16777216:ℚ) (9935028146638,9935028146642) (by decide +kernel)

private def pw851 := cornerPower qLo qHi (462073/16777216:ℚ) (33685558568,33685558572) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (527609/16777216:ℚ) (41566181867,41566181872) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (15856391/16777216:ℚ) (9144159092127,9144159092136) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw849,pw832,![pw850,pw851,pw852,pw853]⟩

private def pw854 := cornerPower qLo qHi (33529153/33554432:ℚ) (9988061953294,9988061953297) (by decide +kernel)

private def pw855 := cornerPower qLo qHi (1073855/33554432:ℚ) (42735749104,42735749108) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (942783/33554432:ℚ) (34768600371,34768600375) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (31563073/33554432:ℚ) (9075834684079,9075834684088) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw849,pw122,![pw854,pw855,pw856,pw857]⟩

private def gap119Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw848.cert.values.hi

private theorem gap119 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap119Cap:ℝ) :=
  momentBlendGap_rational_separated pw848 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011110 : Fin 3 → ℚ := ![(5505/65536:ℚ), (21187/65536:ℚ), (-3970495/4194304:ℚ)]

private def mixed_11000000000011110 : ℚ := (-3391/512:ℚ)

private def form_11000000000011110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011110 mixed_11000000000011110

private theorem check_11000000000011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011110) (cross:=mixed_11000000000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011110) (ps:=profiles) box_11000000000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt195 pt194 pt197 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw123,pw71] (by decide +kernel) (gx:=gap119Cap) (gy:=gap118Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap119) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap118) hp (by decide +kernel) hx hy)

private def box_11000000000011111 : RayRectangle := box_1100000000001111.half false true

private def box_110000000000111110 : RayRectangle := box_11000000000011111.half true false

private def pw858 := cornerPower qLo qHi (33473791/33554432:ℚ) (9961935553185,9961935553188) (by decide +kernel)

private def pw859 := cornerPower qLo qHi (998145/33554432:ℚ) (38059719129,38059719134) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (31638783/33554432:ℚ) (9110363685239,9110363685248) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw849,pw849,![pw858,pw859,pw859,pw860]⟩

private def pw861 := cornerPower qLo qHi (16771999/16777216:ℚ) (9995071889579,9995071889582) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (463969/16777216:ℚ) (33904895156,33904895160) (by decide +kernel)

private def pw863 := cornerPower qLo qHi (529505/16777216:ℚ) (41803178002,41803178006) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (15788959/16777216:ℚ) (9082601217400,9082601217409) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw122,pw849,![pw861,pw862,pw863,pw864]⟩

private def pw865 := cornerPower (2-qHi) (2-qLo) (256/7:ℚ) (44541261777816,44541261779528) (by decide +kernel)

private def gap120Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (1/32:ℚ) pw865.cert.values.hi

private theorem gap120 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap120Cap:ℝ) :=
  momentBlendGap_rational_separated pw865 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000111110 : Fin 3 → ℚ := ![(1893/16384:ℚ), (10353/32768:ℚ), (-3972829/4194304:ℚ)]

private def mixed_110000000000111110 : ℚ := (-1749/256:ℚ)

private def form_110000000000111110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000111110 mixed_110000000000111110

private theorem check_110000000000111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000111110) (cross:=mixed_110000000000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000111110) (ps:=profiles) box_110000000000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt197 pt199 pt196 pt200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap120Cap) (gy:=gap119Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap120) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap119) hp (by decide +kernel) hx hy)

private def box_110000000000111111 : RayRectangle := box_11000000000011111.half true true

private def box_1100000000001111110 : RayRectangle := box_110000000000111111.half false false

private def box_11000000000011111100 : RayRectangle := box_1100000000001111110.half true false

private def pw866 := cornerPower qLo qHi (15/512:ℚ) (37150892412,37150892417) (by decide +kernel)

private def pw867 := cornerPower qLo qHi (33501683/33554432:ℚ) (9975095171479,9975095171482) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (1035789/33554432:ℚ) (40359712647,40359712652) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (970253/33554432:ℚ) (36387887555,36387887559) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (31601139/33554432:ℚ) (9093189366572,9093189366581) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw849,pw866,![pw867,pw868,pw869,pw870]⟩

private def pw871 := cornerPower qLo qHi (16754555/16777216:ℚ) (9978600356898,9978600356901) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (481413/16777216:ℚ) (35947403881,35947403885) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (514181/16777216:ℚ) (39901996199,39901996203) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (15804283/16777216:ℚ) (9096576838977,9096576838985) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw866,pw849,![pw871,pw872,pw873,pw874]⟩

private def pw875 := cornerPower qLo qHi (33537429/33554432:ℚ) (9991969727567,9991969727570) (by decide +kernel)

private def pw876 := cornerPower qLo qHi (1000043/33554432:ℚ) (38174489174,38174489178) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (31571349/33554432:ℚ) (9079606756949,9079606756958) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw866,pw866,![pw875,pw876,pw876,pw877]⟩

private def gap121Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (15/512:ℚ) pw865.cert.values.hi

private theorem gap121 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((15/512:ℚ):ℝ) (gap121Cap:ℝ) :=
  momentBlendGap_rational_separated pw865 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000011111100 : Fin 3 → ℚ := ![(3427/32768:ℚ), (5427/16384:ℚ), (-15895313/16777216:ℚ)]

private def mixed_11000000000011111100 : ℚ := (-427/64:ℚ)

private def form_11000000000011111100 : CornerBilinear := cornerBilinearOf 2 shift_11000000000011111100 mixed_11000000000011111100

private theorem check_11000000000011111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011111100) (cross:=mixed_11000000000011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011111100) (ps:=profiles) box_11000000000011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt199 pt201 pt202 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw124,pw71] (by decide +kernel) (gx:=gap121Cap) (gy:=gap121Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap121) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap121) hp (by decide +kernel) hx hy)

private def box_11000000000011111101 : RayRectangle := box_1100000000001111110.half true true

private theorem check_11000000000011111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000011111101) (main:=2) ![(827/262144:ℚ), (1847/524288:ℚ), (1:ℚ)] ![(3919/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001111110 :=
  adaptiveCornerCheck_split box_1100000000001111110 true check_11000000000011111100 check_11000000000011111101

private def box_1100000000001111111 : RayRectangle := box_110000000000111111.half false true

private theorem check_1100000000001111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001111111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000001111111) (main:=2) ![(1847/524288:ℚ), (827/262144:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000111111 :=
  adaptiveCornerCheck_split box_110000000000111111 false check_1100000000001111110 check_1100000000001111111

private theorem check_11000000000011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011111 :=
  adaptiveCornerCheck_split box_11000000000011111 true check_110000000000111110 check_110000000000111111

private theorem check_1100000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001111 :=
  adaptiveCornerCheck_split box_1100000000001111 false check_11000000000011110 check_11000000000011111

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

private def pw878 := cornerPower qLo qHi (33140657/33554432:ℚ) (9805257184932,9805257184936) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (1986639/33554432:ℚ) (113305503180,113305503187) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (413775/33554432:ℚ) (9426041324,9426041327) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (31567793/33554432:ℚ) (9077985916237,9077985916246) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw3,pw268,![pw878,pw879,pw880,pw881]⟩

private def pw882 := cornerPower qLo qHi (33144715/33554432:ℚ) (9807160209797,9807160209801) (by decide +kernel)

private def pw883 := cornerPower qLo qHi (1458293/33554432:ℚ) (69411509028,69411509033) (by decide +kernel)

private def pw884 := cornerPower qLo qHi (671861/33554432:ℚ) (20323009162,20323009166) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (31833995/33554432:ℚ) (9199616887951,9199616887959) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw162,pw122,![pw882,pw883,pw884,pw885]⟩

private def pw886 := cornerPower qLo qHi (33318255/33554432:ℚ) (9888670351325,9888670351329) (by decide +kernel)

private def pw887 := cornerPower qLo qHi (1809041/33554432:ℚ) (97676415074,97676415080) (by decide +kernel)

private def pw888 := cornerPower qLo qHi (498321/33554432:ℚ) (12656308277,12656308281) (by decide +kernel)

private def pw889 := cornerPower qLo qHi (31483247/33554432:ℚ) (9039480937829,9039480937838) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw162,pw268,![pw886,pw887,pw888,pw889]⟩

private def gap122Cap : ℚ := 4*(pw315.cert.values.hi)

private theorem gap122 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap122Cap:ℝ) :=
  momentBlendGap_rational_uniform pw315 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001000 : Fin 3 → ℚ := ![(-13097/8192:ℚ), (17131/131072:ℚ), (-15679795/16777216:ℚ)]

private def mixed_110000000001000 : ℚ := (27171/1024:ℚ)

private def form_110000000001000 : CornerBilinear := cornerBilinearOf 2 shift_110000000001000 mixed_110000000001000

private theorem check_110000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001000) (cross:=mixed_110000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001000) (ps:=profiles) box_110000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt204 pt205 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw124,pw71] (by decide +kernel) (gx:=gap122Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_110000000001001 : RayRectangle := box_11000000000100.half true true

private def pw890 := cornerPower qLo qHi (33467979/33554432:ℚ) (9959194222869,9959194222873) (by decide +kernel)

private def pw891 := cornerPower qLo qHi (2183605/33554432:ℚ) (131619984243,131619984250) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (348597/33554432:ℚ) (7183627041,7183627044) (by decide +kernel)

private def pw893 := cornerPower qLo qHi (31108683/33554432:ℚ) (8869620344682,8869620344692) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw162,pw65,![pw890,pw891,pw892,pw893]⟩

private def shift_110000000001001 : Fin 3 → ℚ := ![(-9185/131072:ℚ), (124867/262144:ℚ), (-7975805/8388608:ℚ)]

private def mixed_110000000001001 : ℚ := (-12447/2048:ℚ)

private def form_110000000001001 : CornerBilinear := cornerBilinearOf 2 shift_110000000001001 mixed_110000000001001

private theorem check_110000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001001) (cross:=mixed_110000000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001001) (ps:=profiles) box_110000000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt204 pt30 pt206 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw145,pw124,pw71] (by decide +kernel) (gx:=gap122Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_11000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000100 :=
  adaptiveCornerCheck_split box_11000000000100 true check_110000000001000 check_110000000001001

private def box_11000000000101 : RayRectangle := box_1100000000010.half false true

private def box_110000000001010 : RayRectangle := box_11000000000101.half true false

private def pw894 := cornerPower qLo qHi (16744721/16777216:ℚ) (9969319002425,9969319002429) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (818927/16777216:ℚ) (83437593647,83437593653) (by decide +kernel)

private def pw896 := cornerPower qLo qHi (294639/16777216:ℚ) (16508583463,16508583467) (by decide +kernel)

private def pw897 := cornerPower qLo qHi (15696145/16777216:ℚ) (8998123672251,8998123672260) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw136,pw268,![pw894,pw895,pw896,pw897]⟩

private def gap123Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw316.cert.values.hi

private theorem gap123 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap123Cap:ℝ) :=
  momentBlendGap_rational_separated pw316 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001010 : Fin 3 → ℚ := ![(-2615/131072:ℚ), (6319/16384:ℚ), (-3971683/4194304:ℚ)]

private def mixed_110000000001010 : ℚ := (-3125/512:ℚ)

private def form_110000000001010 : CornerBilinear := cornerBilinearOf 2 shift_110000000001010 mixed_110000000001010

private theorem check_110000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001010) (cross:=mixed_110000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001010) (ps:=profiles) box_110000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt205 pt206 pt191 pt208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw124,pw71] (by decide +kernel) (gx:=gap123Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap123) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_110000000001011 : RayRectangle := box_11000000000101.half true true

private theorem check_110000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000001011) (main:=2) ![(445/1048576:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000101 :=
  adaptiveCornerCheck_split box_11000000000101 true check_110000000001010 check_110000000001011

private theorem check_1100000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_split box_1100000000010 false check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def box_11000000000110 : RayRectangle := box_1100000000011.half true false

private def box_110000000001100 : RayRectangle := box_11000000000110.half false false

private def box_1100000000011000 : RayRectangle := box_110000000001100.half true false

private def box_11000000000110000 : RayRectangle := box_1100000000011000.half false false

private def pw898 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw899 := cornerPower qLo qHi (16699745/16777216:ℚ) (9926911181768,9926911181771) (by decide +kernel)

private def pw900 := cornerPower qLo qHi (732831/16777216:ℚ) (69968252573,69968252578) (by decide +kernel)

private def pw901 := cornerPower qLo qHi (339615/16777216:ℚ) (20677434689,20677434693) (by decide +kernel)

private def pw902 := cornerPower qLo qHi (15782241/16777216:ℚ) (9076476843638,9076476843647) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw136,pw898,![pw899,pw900,pw901,pw902]⟩

private def pw903 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw904 := cornerPower qLo qHi (16690151/16777216:ℚ) (9917873646282,9917873646286) (by decide +kernel)

private def pw905 := cornerPower qLo qHi (611353/16777216:ℚ) (52498367721,52498367726) (by decide +kernel)

private def pw906 := cornerPower qLo qHi (414745/16777216:ℚ) (28383265591,28383265595) (by decide +kernel)

private def pw907 := cornerPower qLo qHi (15838183/16777216:ℚ) (9127522102182,9127522102191) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw903,pw122,![pw904,pw905,pw906,pw907]⟩

private def pw908 := cornerPower qLo qHi (16739789/16777216:ℚ) (9964665368465,9964665368468) (by decide +kernel)

private def pw909 := cornerPower qLo qHi (692787/16777216:ℚ) (64006110938,64006110943) (by decide +kernel)

private def pw910 := cornerPower qLo qHi (365107/16777216:ℚ) (23190881289,23190881293) (by decide +kernel)

private def pw911 := cornerPower qLo qHi (15756749/16777216:ℚ) (9053251279678,9053251279687) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw903,pw898,![pw908,pw909,pw910,pw911]⟩

private def gap124Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw163.cert.values.hi

private theorem gap124 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap124Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap125Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw124.cert.values.hi

private theorem gap125 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap125Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000110000 : Fin 3 → ℚ := ![(347/16384:ℚ), (5967/16384:ℚ), (-7942621/8388608:ℚ)]

private def mixed_11000000000110000 : ℚ := (-797/128:ℚ)

private def form_11000000000110000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000110000 mixed_11000000000110000

private theorem check_11000000000110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000110000) (cross:=mixed_11000000000110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000110000) (ps:=profiles) box_11000000000110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt191 pt209 pt210 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw124,pw71] (by decide +kernel) (gx:=gap124Cap) (gy:=gap125Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap124) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap125) hp (by decide +kernel) hx hy)

private def box_11000000000110001 : RayRectangle := box_1100000000011000.half false true

private def box_110000000001100010 : RayRectangle := box_11000000000110001.half true false

private def pw912 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw913 := cornerPower qLo qHi (4178841/4194304:ℚ) (9941630757213,9941630757216) (by decide +kernel)

private def pw914 := cornerPower qLo qHi (162919/4194304:ℚ) (58091441332,58091441337) (by decide +kernel)

private def pw915 := cornerPower qLo qHi (97383/4194304:ℚ) (25697514713,25697514717) (by decide +kernel)

private def pw916 := cornerPower qLo qHi (3949465/4194304:ℚ) (9090718041594,9090718041603) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw903,pw912,![pw913,pw914,pw915,pw916]⟩

private def pw917 := cornerPower qLo qHi (33507607/33554432:ℚ) (9977890976782,9977890976785) (by decide +kernel)

private def pw918 := cornerPower qLo qHi (1226473/33554432:ℚ) (52754951601,52754951606) (by decide +kernel)

private def pw919 := cornerPower qLo qHi (833257/33554432:ℚ) (28587835584,28587835588) (by decide +kernel)

private def pw920 := cornerPower qLo qHi (31541527/33554432:ℚ) (9066017064110,9066017064119) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw832,pw912,![pw917,pw918,pw919,pw920]⟩

private def pw921 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap126Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (3/128:ℚ) pw921.cert.values.hi

private theorem gap126 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap126Cap:ℝ) :=
  momentBlendGap_rational_separated pw921 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap127Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw124.cert.values.hi

private theorem gap127 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap127Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000001100010 : Fin 3 → ℚ := ![(51/1024:ℚ), (23225/65536:ℚ), (-7944159/8388608:ℚ)]

private def mixed_110000000001100010 : ℚ := (-1623/256:ℚ)

private def form_110000000001100010 : CornerBilinear := cornerBilinearOf 2 shift_110000000001100010 mixed_110000000001100010

private theorem check_110000000001100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001100010) (cross:=mixed_110000000001100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001100010) (ps:=profiles) box_110000000001100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt210 pt212 pt194 pt213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw124,pw71] (by decide +kernel) (gx:=gap126Cap) (gy:=gap127Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap126) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap127) hp (by decide +kernel) hx hy)

private def box_110000000001100011 : RayRectangle := box_11000000000110001.half true true

private def box_1100000000011000110 : RayRectangle := box_110000000001100011.half false false

private def pw922 := cornerPower qLo qHi (11/512:ℚ) (22723596135,22723596139) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (8367343/8388608:ℚ) (9959851230039,9959851230042) (by decide +kernel)

private def pw924 := cornerPower qLo qHi (316177/8388608:ℚ) (55385283483,55385283488) (by decide +kernel)

private def pw925 := cornerPower qLo qHi (201489/8388608:ℚ) (27117560142,27117560146) (by decide +kernel)

private def pw926 := cornerPower qLo qHi (7892207/8388608:ℚ) (9078457662850,9078457662859) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw922,pw912,![pw923,pw924,pw925,pw926]⟩

private def pw927 := cornerPower qLo qHi (16759509/16777216:ℚ) (9983277162097,9983277162100) (by decide +kernel)

private def pw928 := cornerPower qLo qHi (673067/16777216:ℚ) (61142577252,61142577258) (by decide +kernel)

private def pw929 := cornerPower qLo qHi (378155/16777216:ℚ) (24518135208,24518135212) (by decide +kernel)

private def pw930 := cornerPower qLo qHi (15743701/16777216:ℚ) (9041371847398,9041371847407) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw922,pw898,![pw927,pw928,pw929,pw930]⟩

private def gap128Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (11/512:ℚ) pw921.cert.values.hi

private theorem gap128 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((11/512:ℚ):ℝ) (gap128Cap:ℝ) :=
  momentBlendGap_rational_separated pw921 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw931 := cornerPower (2-qHi) (2-qLo) (256/9:ℚ) (40129474075564,40129474076999) (by decide +kernel)

private def gap129Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (5/128:ℚ) pw931.cert.values.hi

private theorem gap129 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap129Cap:ℝ) :=
  momentBlendGap_rational_separated pw931 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000011000110 : Fin 3 → ℚ := ![(161/4096:ℚ), (12323/32768:ℚ), (-7949531/8388608:ℚ)]

private def mixed_1100000000011000110 : ℚ := (-199/32:ℚ)

private def form_1100000000011000110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000011000110 mixed_1100000000011000110

private theorem check_1100000000011000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000011000110) (cross:=mixed_1100000000011000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000011000110) (ps:=profiles) box_1100000000011000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt212 pt211 pt214 pt215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw124,pw71] (by decide +kernel) (gx:=gap128Cap) (gy:=gap129Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap128) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap129) hp (by decide +kernel) hx hy)

private def box_1100000000011000111 : RayRectangle := box_110000000001100011.half false true

private theorem check_1100000000011000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000011000111) (main:=2) ![(2249/1048576:ℚ), (4945/1048576:ℚ), (1:ℚ)] ![(43/16384:ℚ), (6179/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000001100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001100011 :=
  adaptiveCornerCheck_split box_110000000001100011 false check_1100000000011000110 check_1100000000011000111

private theorem check_11000000000110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110001 :=
  adaptiveCornerCheck_split box_11000000000110001 true check_110000000001100010 check_110000000001100011

private theorem check_1100000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011000 :=
  adaptiveCornerCheck_split box_1100000000011000 false check_11000000000110000 check_11000000000110001

private def box_1100000000011001 : RayRectangle := box_110000000001100.half true true

private theorem check_1100000000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000011001) (main:=2) ![⟨(19537599744,19537599748),
    (877914951986,877914952028),
    (1112907909340,1112907909388)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9582488958570,9582488958580),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001100 :=
  adaptiveCornerCheck_split box_110000000001100 true check_1100000000011000 check_1100000000011001

private def box_110000000001101 : RayRectangle := box_11000000000110.half false true

private def box_1100000000011010 : RayRectangle := box_110000000001101.half true false

private def box_11000000000110100 : RayRectangle := box_1100000000011010.half false false

private def box_110000000001101000 : RayRectangle := box_11000000000110100.half true false

private def box_1100000000011010000 : RayRectangle := box_110000000001101000.half false false

private def pw932 := cornerPower qLo qHi (13/512:ℚ) (29611959643,29611959648) (by decide +kernel)

private def pw933 := cornerPower qLo qHi (8373141/8388608:ℚ) (9970792065398,9970792065401) (by decide +kernel)

private def pw934 := cornerPower qLo qHi (277611/8388608:ℚ) (45066532012,45066532016) (by decide +kernel)

private def pw935 := cornerPower qLo qHi (228459/8388608:ℚ) (33091869294,33091869299) (by decide +kernel)

private def pw936 := cornerPower qLo qHi (7898005/8388608:ℚ) (9089030805834,9089030805842) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw932,pw122,![pw933,pw934,pw935,pw936]⟩

private def pw937 := cornerPower qLo qHi (33545433/33554432:ℚ) (9995749605090,9995749605093) (by decide +kernel)

private def pw938 := cornerPower qLo qHi (1188647/33554432:ℚ) (50199531750,50199531755) (by decide +kernel)

private def pw939 := cornerPower qLo qHi (860967/33554432:ℚ) (30109232538,30109232542) (by decide +kernel)

private def pw940 := cornerPower qLo qHi (31513817/33554432:ℚ) (9053396530608,9053396530617) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw932,pw912,![pw937,pw938,pw939,pw940]⟩

private def gap130Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (13/512:ℚ) pw848.cert.values.hi

private theorem gap130 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((13/512:ℚ):ℝ) (gap130Cap:ℝ) :=
  momentBlendGap_rational_separated pw848 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000011010000 : Fin 3 → ℚ := ![(1161/16384:ℚ), (23327/65536:ℚ), (-7948299/8388608:ℚ)]

private def mixed_1100000000011010000 : ℚ := (-205/32:ℚ)

private def form_1100000000011010000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000011010000 mixed_1100000000011010000

private theorem check_1100000000011010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000011010000) (cross:=mixed_1100000000011010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000011010000) (ps:=profiles) box_1100000000011010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt194 pt213 pt216 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw123,pw124,pw71] (by decide +kernel) (gx:=gap130Cap) (gy:=gap127Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap130) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap127) hp (by decide +kernel) hx hy)

private def box_1100000000011010001 : RayRectangle := box_110000000001101000.half false true

private theorem check_1100000000011010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011010001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000011010001) (main:=2) ![(1469/524288:ℚ), (1/256:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (2615/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000001101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001101000 :=
  adaptiveCornerCheck_split box_110000000001101000 false check_1100000000011010000 check_1100000000011010001

private def box_110000000001101001 : RayRectangle := box_11000000000110100.half true true

private theorem check_110000000001101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001101001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000001101001) (main:=2) ![(323/131072:ℚ), (4945/1048576:ℚ), (1:ℚ)] ![(3513/1048576:ℚ), (6179/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110100 :=
  adaptiveCornerCheck_split box_11000000000110100 true check_110000000001101000 check_110000000001101001

private def box_11000000000110101 : RayRectangle := box_1100000000011010.half false true

private theorem check_11000000000110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000110101) (main:=2) ![(827/262144:ℚ), (1/256:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (6179/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011010 :=
  adaptiveCornerCheck_split box_1100000000011010 false check_11000000000110100 check_11000000000110101

private def box_1100000000011011 : RayRectangle := box_110000000001101.half true true

private theorem check_1100000000011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000011011) (main:=2) ![(323/131072:ℚ), (5853/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001101 :=
  adaptiveCornerCheck_split box_110000000001101 true check_1100000000011010 check_1100000000011011

private theorem check_11000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000110 :=
  adaptiveCornerCheck_split box_11000000000110 false check_110000000001100 check_110000000001101

private def box_11000000000111 : RayRectangle := box_1100000000011.half true true

private theorem check_11000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000111) (main:=2) ![(1351/1048576:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_split box_1100000000011 true check_11000000000110 check_11000000000111

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def box_11000000001000 : RayRectangle := box_1100000000100.half false false

private def box_110000000010000 : RayRectangle := box_11000000001000.half true false

private def pw941 := cornerPower qLo qHi (8272243/8388608:ℚ) (9781031102028,9781031102032) (by decide +kernel)

private def pw942 := cornerPower qLo qHi (181901/8388608:ℚ) (23059639507,23059639511) (by decide +kernel)

private def pw943 := cornerPower qLo qHi (378509/8388608:ℚ) (73663569761,73663569767) (by decide +kernel)

private def pw944 := cornerPower qLo qHi (7944563/8388608:ℚ) (9174097785657,9174097785665) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw122,pw162,![pw941,pw942,pw943,pw944]⟩

private def pw945 := cornerPower qLo qHi (33453951/33554432:ℚ) (9952578821249,9952578821252) (by decide +kernel)

private def pw946 := cornerPower qLo qHi (362625/33554432:ℚ) (7647168806,7647168809) (by decide +kernel)

private def pw947 := cornerPower qLo qHi (1673345/33554432:ℚ) (86321356062,86321356068) (by decide +kernel)

private def pw948 := cornerPower qLo qHi (31618943/33554432:ℚ) (9101310593189,9101310593197) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw268,pw162,![pw945,pw946,pw947,pw948]⟩

private def shift_110000000010000 : Fin 3 → ℚ := ![(-19879/65536:ℚ), (21077/65536:ℚ), (-968305/1048576:ℚ)]

private def mixed_110000000010000 : ℚ := (-23319/2048:ℚ)

private def form_110000000010000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010000 mixed_110000000010000

private theorem check_110000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010000) (cross:=mixed_110000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010000) (ps:=profiles) box_110000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt218 pt61 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap27Cap) (gy:=gap122Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) hp (by decide +kernel) hx hy)

private def box_110000000010001 : RayRectangle := box_11000000001000.half true true

private def box_1100000000100010 : RayRectangle := box_110000000010001.half false false

private def pw949 := cornerPower qLo qHi (8331785/8388608:ℚ) (9892850251848,9892850251851) (by decide +kernel)

private def pw950 := cornerPower qLo qHi (122359/8388608:ℚ) (12300514869,12300514872) (by decide +kernel)

private def pw951 := cornerPower qLo qHi (384503/8388608:ℚ) (75521009735,75521009741) (by decide +kernel)

private def pw952 := cornerPower qLo qHi (7938569/8388608:ℚ) (9163129639601,9163129639609) (by decide +kernel)

private def pt220 : CornerPoint qLo qHi := ⟨pw898,pw162,![pw949,pw950,pw951,pw952]⟩

private def pw953 := cornerPower qLo qHi (16742989/16777216:ℚ) (9967684666537,9967684666541) (by decide +kernel)

private def pw954 := cornerPower qLo qHi (296371/16777216:ℚ) (16662658365,16662658369) (by decide +kernel)

private def pw955 := cornerPower qLo qHi (689587/16777216:ℚ) (63538156915,63538156921) (by decide +kernel)

private def pw956 := cornerPower qLo qHi (15825485/16777216:ℚ) (9115926321597,9115926321606) (by decide +kernel)

private def pt221 : CornerPoint qLo qHi := ⟨pw898,pw136,![pw953,pw954,pw955,pw956]⟩

private def shift_1100000000100010 : Fin 3 → ℚ := ![(-208833/131072:ℚ), (-536451/131072:ℚ), (-14691561/16777216:ℚ)]

private def mixed_1100000000100010 : ℚ := (101737/1024:ℚ)

private def form_1100000000100010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100010 mixed_1100000000100010

private theorem check_1100000000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100010) (cross:=mixed_1100000000100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100010) (ps:=profiles) box_1100000000100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt218 pt192 pt220 pt221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap125Cap) (gy:=gap123Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap125) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap123) hp (by decide +kernel) hx hy)

private def box_1100000000100011 : RayRectangle := box_110000000010001.half false true

private def box_11000000001000110 : RayRectangle := box_1100000000100011.half true false

private def pw957 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw958 := cornerPower qLo qHi (16707005/16777216:ℚ) (9933752111406,9933752111409) (by decide +kernel)

private def pw959 := cornerPower qLo qHi (266819/16777216:ℚ) (14107171941,14107171945) (by decide +kernel)

private def pw960 := cornerPower qLo qHi (725571/16777216:ℚ) (68872806872,68872806877) (by decide +kernel)

private def pw961 := cornerPower qLo qHi (15855037/16777216:ℚ) (9142921532207,9142921532215) (by decide +kernel)

private def pt222 : CornerPoint qLo qHi := ⟨pw898,pw957,![pw958,pw959,pw960,pw961]⟩

private def pw962 := cornerPower qLo qHi (33529145/33554432:ℚ) (9988058176115,9988058176118) (by decide +kernel)

private def pw963 := cornerPower qLo qHi (418503/33554432:ℚ) (9597321966,9597321969) (by decide +kernel)

private def pw964 := cornerPower qLo qHi (1598151/33554432:ℚ) (80254654800,80254654805) (by decide +kernel)

private def pw965 := cornerPower qLo qHi (31563065/33554432:ℚ) (9075831038082,9075831038091) (by decide +kernel)

private def pt223 : CornerPoint qLo qHi := ⟨pw268,pw957,![pw962,pw963,pw964,pw965]⟩

private def pw966 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap131Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw966.cert.values.hi

private theorem gap131 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap131Cap:ℝ) :=
  momentBlendGap_rational_separated pw966 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap132Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw316.cert.values.hi

private theorem gap132 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap132Cap:ℝ) :=
  momentBlendGap_rational_separated pw316 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000110 : Fin 3 → ℚ := ![(-19091/131072:ℚ), (-39857/32768:ℚ), (-15625369/16777216:ℚ)]

private def mixed_11000000001000110 : ℚ := (2919/128:ℚ)

private def form_11000000001000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000110 mixed_11000000001000110

private theorem check_11000000001000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000110) (cross:=mixed_11000000001000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000110) (ps:=profiles) box_11000000001000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt220 pt222 pt219 pt223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap131Cap) (gy:=gap132Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap131) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap132) hp (by decide +kernel) hx hy)

private def box_11000000001000111 : RayRectangle := box_1100000000100011.half true true

private def box_110000000010001110 : RayRectangle := box_11000000001000111.half false false

private def pw967 := cornerPower qLo qHi (11/256:ℚ) (68170788409,68170788415) (by decide +kernel)

private def pw968 := cornerPower qLo qHi (8368603/8388608:ℚ) (9962228475040,9962228475043) (by decide +kernel)

private def pw969 := cornerPower qLo qHi (118309/8388608:ℚ) (11661491331,11661491335) (by decide +kernel)

private def pw970 := cornerPower qLo qHi (380453/8388608:ℚ) (74264111551,74264111556) (by decide +kernel)

private def pw971 := cornerPower qLo qHi (7909851/8388608:ℚ) (9110647104284,9110647104293) (by decide +kernel)

private def pt224 : CornerPoint qLo qHi := ⟨pw967,pw957,![pw968,pw969,pw970,pw971]⟩

private def pw972 := cornerPower qLo qHi (16772493/16777216:ℚ) (9995538496070,9995538496073) (by decide +kernel)

private def pw973 := cornerPower qLo qHi (266867/16777216:ℚ) (14111194536,14111194539) (by decide +kernel)

private def pw974 := cornerPower qLo qHi (725619/16777216:ℚ) (68880028523,68880028528) (by decide +kernel)

private def pw975 := cornerPower qLo qHi (15789453/16777216:ℚ) (9083051625990,9083051625998) (by decide +kernel)

private def pt225 : CornerPoint qLo qHi := ⟨pw967,pw136,![pw972,pw973,pw974,pw975]⟩

private def gap133Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (11/256:ℚ) pw966.cert.values.hi

private theorem gap133 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((11/256:ℚ):ℝ) (gap133Cap:ℝ) :=
  momentBlendGap_rational_separated pw966 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw976 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap134Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw976.cert.values.hi

private theorem gap134 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap134Cap:ℝ) :=
  momentBlendGap_rational_separated pw976 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010001110 : Fin 3 → ℚ := ![(119/8192:ℚ), (-5093/16384:ℚ), (-7887525/8388608:ℚ)]

private def mixed_110000000010001110 : ℚ := (697/128:ℚ)

private def form_110000000010001110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010001110 mixed_110000000010001110

private theorem check_110000000010001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010001110) (cross:=mixed_110000000010001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010001110) (ps:=profiles) box_110000000010001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt222 pt221 pt224 pt225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap133Cap) (gy:=gap134Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap133) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap134) hp (by decide +kernel) hx hy)

private def box_110000000010001111 : RayRectangle := box_11000000001000111.half false true

private def box_1100000000100011110 : RayRectangle := box_110000000010001111.half true false

private def box_11000000001000111100 : RayRectangle := box_1100000000100011110.half false false

private def pw977 := cornerPower qLo qHi (7/512:ℚ) (11100880060,11100880063) (by decide +kernel)

private def pw978 := cornerPower qLo qHi (16754989/16777216:ℚ) (9979010040653,9979010040656) (by decide +kernel)

private def pw979 := cornerPower qLo qHi (251603/16777216:ℚ) (12853515651,12853515655) (by decide +kernel)

private def pw980 := cornerPower qLo qHi (743123/16777216:ℚ) (71532094338,71532094343) (by decide +kernel)

private def pw981 := cornerPower qLo qHi (15804717/16777216:ℚ) (9096972766236,9096972766245) (by decide +kernel)

private def pt226 : CornerPoint qLo qHi := ⟨pw967,pw977,![pw978,pw979,pw980,pw981]⟩

private def pw982 := cornerPower qLo qHi (23/512:ℚ) (73146957020,73146957025) (by decide +kernel)

private def pw983 := cornerPower qLo qHi (33502053/33554432:ℚ) (9975269782857,9975269782860) (by decide +kernel)

private def pw984 := cornerPower qLo qHi (445595/33554432:ℚ) (10600520507,10600520510) (by decide +kernel)

private def pw985 := cornerPower qLo qHi (1559707/33554432:ℚ) (77216406418,77216406423) (by decide +kernel)

private def pw986 := cornerPower qLo qHi (31601509/33554432:ℚ) (9093358113433,9093358113441) (by decide +kernel)

private def pt227 : CornerPoint qLo qHi := ⟨pw982,pw957,![pw983,pw984,pw985,pw986]⟩

private def pw987 := cornerPower qLo qHi (8384543/8388608:ℚ) (9992320586034,9992320586038) (by decide +kernel)

private def pw988 := cornerPower qLo qHi (118753/8388608:ℚ) (11730932091,11730932095) (by decide +kernel)

private def pw989 := cornerPower qLo qHi (380897/8388608:ℚ) (74401524648,74401524654) (by decide +kernel)

private def pw990 := cornerPower qLo qHi (7893023/8388608:ℚ) (9079945433162,9079945433171) (by decide +kernel)

private def pt228 : CornerPoint qLo qHi := ⟨pw982,pw977,![pw987,pw988,pw989,pw990]⟩

private def pw991 := cornerPower (2-qHi) (2-qLo) (256/11:ℚ) (36922651151188,36922651152430) (by decide +kernel)

private def gap135Cap : ℚ := cornerBlendUpper qHi (11/256:ℚ) (23/512:ℚ) pw991.cert.values.hi

private theorem gap135 : MomentBlendGap criticalQ ((11/256:ℚ):ℝ) ((23/512:ℚ):ℝ) (gap135Cap:ℝ) :=
  momentBlendGap_rational_separated pw991 (B:=(11/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap136Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (7/512:ℚ) pw976.cert.values.hi

private theorem gap136 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap136Cap:ℝ) :=
  momentBlendGap_rational_separated pw976 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000111100 : Fin 3 → ℚ := ![(8445/32768:ℚ), (1171/4096:ℚ), (-7974347/8388608:ℚ)]

private def mixed_11000000001000111100 : ℚ := (-553/64:ℚ)

private def form_11000000001000111100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000111100 mixed_11000000001000111100

private theorem check_11000000001000111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000111100) (cross:=mixed_11000000001000111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000111100) (ps:=profiles) box_11000000001000111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt224 pt226 pt227 pt228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap135Cap) (gy:=gap136Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap135) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap136) hp (by decide +kernel) hx hy)

private def box_11000000001000111101 : RayRectangle := box_1100000000100011110.half false true

private def box_110000000010001111010 : RayRectangle := box_11000000001000111101.half true false

private def pw992 := cornerPower qLo qHi (13/1024:ℚ) (9870653213,9870653217) (by decide +kernel)

private def pw993 := cornerPower qLo qHi (33520185/33554432:ℚ) (9983828066333,9983828066336) (by decide +kernel)

private def pw994 := cornerPower qLo qHi (460231/33554432:ℚ) (11157657492,11157657496) (by decide +kernel)

private def pw995 := cornerPower qLo qHi (1541575/33554432:ℚ) (75798493098,75798493103) (by decide +kernel)

private def pw996 := cornerPower qLo qHi (31586873/33554432:ℚ) (9086683916323,9086683916332) (by decide +kernel)

private def pt229 : CornerPoint qLo qHi := ⟨pw982,pw992,![pw993,pw994,pw995,pw996]⟩

private def pw997 := cornerPower qLo qHi (16773781/16777216:ℚ) (9996755111123,9996755111126) (by decide +kernel)

private def pw998 := cornerPower qLo qHi (216427/16777216:ℚ) (10124147130,10124147134) (by decide +kernel)

private def pw999 := cornerPower qLo qHi (789867/16777216:ℚ) (78793750826,78793750831) (by decide +kernel)

private def pw1000 := cornerPower qLo qHi (15774357/16777216:ℚ) (9069291446494,9069291446503) (by decide +kernel)

private def pt230 : CornerPoint qLo qHi := ⟨pw268,pw992,![pw997,pw998,pw999,pw1000]⟩

private def pw1001 := cornerPower (2-qHi) (2-qLo) (512/23:ℚ) (36247704917512,36247704918714) (by decide +kernel)

private def gap137Cap : ℚ := cornerBlendUpper qHi (23/512:ℚ) (3/64:ℚ) pw1001.cert.values.hi

private theorem gap137 : MomentBlendGap criticalQ ((23/512:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap137Cap:ℝ) :=
  momentBlendGap_rational_separated pw1001 (B:=(23/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1002 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap138Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (13/1024:ℚ) pw976.cert.values.hi

private theorem gap138 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((13/1024:ℚ):ℝ) (gap138Cap:ℝ) :=
  momentBlendGap_rational_separated pw976 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010001111010 : Fin 3 → ℚ := ![(1137/4096:ℚ), (4807/16384:ℚ), (-15962797/16777216:ℚ)]

private def mixed_110000000010001111010 : ℚ := (-285/32:ℚ)

private def form_110000000010001111010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010001111010 mixed_110000000010001111010

private theorem check_110000000010001111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010001111010) (cross:=mixed_110000000010001111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010001111010) (ps:=profiles) box_110000000010001111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt227 pt229 pt223 pt230 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap137Cap) (gy:=gap138Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap137) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap138) hp (by decide +kernel) hx hy)

private def box_110000000010001111011 : RayRectangle := box_11000000001000111101.half true true

private def box_1100000000100011110110 : RayRectangle := box_110000000010001111011.half false false

private def pw1003 := cornerPower qLo qHi (47/1024:ℚ) (75683264261,75683264266) (by decide +kernel)

private def pw1004 := cornerPower qLo qHi (16766971/16777216:ℚ) (9990323161826,9990323161830) (by decide +kernel)

private def pw1005 := cornerPower qLo qHi (223237/16777216:ℚ) (10633682848,10633682851) (by decide +kernel)

private def pw1006 := cornerPower qLo qHi (780293/16777216:ℚ) (77285390042,77285390047) (by decide +kernel)

private def pw1007 := cornerPower qLo qHi (15783931/16777216:ℚ) (9078017365730,9078017365739) (by decide +kernel)

private def pt231 : CornerPoint qLo qHi := ⟨pw1003,pw992,![pw1004,pw1005,pw1006,pw1007]⟩

private def pw1008 := cornerPower qLo qHi (33552069/33554432:ℚ) (9998883846625,9998883846628) (by decide +kernel)

private def pw1009 := cornerPower qLo qHi (461115/33554432:ℚ) (11191644448,11191644451) (by decide +kernel)

private def pw1010 := cornerPower qLo qHi (1542459/33554432:ℚ) (75867396394,75867396400) (by decide +kernel)

private def pw1011 := cornerPower qLo qHi (31553221/33554432:ℚ) (9071345049033,9071345049042) (by decide +kernel)

private def pt232 : CornerPoint qLo qHi := ⟨pw1003,pw977,![pw1008,pw1009,pw1010,pw1011]⟩

private def gap139Cap : ℚ := cornerBlendUpper qHi (23/512:ℚ) (47/1024:ℚ) pw1001.cert.values.hi

private theorem gap139 : MomentBlendGap criticalQ ((23/512:ℚ):ℝ) ((47/1024:ℚ):ℝ) (gap139Cap:ℝ) :=
  momentBlendGap_rational_separated pw1001 (B:=(23/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1012 := cornerPower (2-qHi) (2-qLo) (1024/13:ℚ) (61243373168978,61243373171832) (by decide +kernel)

private def gap140Cap : ℚ := cornerBlendUpper qHi (13/1024:ℚ) (7/512:ℚ) pw1012.cert.values.hi

private theorem gap140 : MomentBlendGap criticalQ ((13/1024:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap140Cap:ℝ) :=
  momentBlendGap_rational_separated pw1012 (B:=(13/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100011110110 : Fin 3 → ℚ := ![(4447/16384:ℚ), (4837/16384:ℚ), (-3990009/4194304:ℚ)]

private def mixed_1100000000100011110110 : ℚ := (-35/4:ℚ)

private def form_1100000000100011110110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100011110110 mixed_1100000000100011110110

private theorem check_1100000000100011110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100011110110) (cross:=mixed_1100000000100011110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100011110110) (ps:=profiles) box_1100000000100011110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt229 pt228 pt231 pt232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap139Cap) (gy:=gap140Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap139) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap140) hp (by decide +kernel) hx hy)

private def box_1100000000100011110111 : RayRectangle := box_110000000010001111011.half false true

private theorem check_1100000000100011110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000100011110111) (main:=2) ![(947/131072:ℚ), (969/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (1173/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010001111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001111011 :=
  adaptiveCornerCheck_split box_110000000010001111011 false check_1100000000100011110110 check_1100000000100011110111

private theorem check_11000000001000111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000111101 :=
  adaptiveCornerCheck_split box_11000000001000111101 true check_110000000010001111010 check_110000000010001111011

private theorem check_1100000000100011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011110 :=
  adaptiveCornerCheck_split box_1100000000100011110 false check_11000000001000111100 check_11000000001000111101

private def box_1100000000100011111 : RayRectangle := box_110000000010001111.half true true

private def box_11000000001000111110 : RayRectangle := box_1100000000100011111.half false false

private def box_110000000010001111100 : RayRectangle := box_11000000001000111110.half true false

private def box_1100000000100011111000 : RayRectangle := box_110000000010001111100.half false false

private def pw1013 := cornerPower qLo qHi (15/1024:ℚ) (12383630803,12383630807) (by decide +kernel)

private def pw1014 := cornerPower qLo qHi (16763775/16777216:ℚ) (9987305111536,9987305111539) (by decide +kernel)

private def pw1015 := cornerPower qLo qHi (259201/16777216:ℚ) (13474138448,13474138452) (by decide +kernel)

private def pw1016 := cornerPower qLo qHi (734337/16777216:ℚ) (70196287853,70196287859) (by decide +kernel)

private def pw1017 := cornerPower qLo qHi (15797119/16777216:ℚ) (9090042221394,9090042221403) (by decide +kernel)

private def pt233 : CornerPoint qLo qHi := ⟨pw967,pw1013,![pw1014,pw1015,pw1016,pw1017]⟩

private def pw1018 := cornerPower qLo qHi (45/1024:ℚ) (70642700489,70642700495) (by decide +kernel)

private def pw1019 := cornerPower qLo qHi (33524141/33554432:ℚ) (9985695653803,9985695653806) (by decide +kernel)

private def pw1020 := cornerPower qLo qHi (489043/33554432:ℚ) (12284864056,12284864059) (by decide +kernel)

private def pw1021 := cornerPower qLo qHi (1504851/33554432:ℚ) (72956531715,72956531720) (by decide +kernel)

private def pw1022 := cornerPower qLo qHi (31590829/33554432:ℚ) (9088487722914,9088487722923) (by decide +kernel)

private def pt234 : CornerPoint qLo qHi := ⟨pw1018,pw977,![pw1019,pw1020,pw1021,pw1022]⟩

private def pw1023 := cornerPower qLo qHi (33541849/33554432:ℚ) (9994057000994,9994057000997) (by decide +kernel)

private def pw1024 := cornerPower qLo qHi (504103/33554432:ℚ) (12889849706,12889849710) (by decide +kernel)

private def pw1025 := cornerPower qLo qHi (1487143/33554432:ℚ) (71600532498,71600532504) (by decide +kernel)

private def pw1026 := cornerPower qLo qHi (31575769/33554432:ℚ) (9081621561595,9081621561604) (by decide +kernel)

private def pt235 : CornerPoint qLo qHi := ⟨pw1018,pw1013,![pw1023,pw1024,pw1025,pw1026]⟩

private def gap141Cap : ℚ := cornerBlendUpper qHi (11/256:ℚ) (45/1024:ℚ) pw991.cert.values.hi

private theorem gap141 : MomentBlendGap criticalQ ((11/256:ℚ):ℝ) ((45/1024:ℚ):ℝ) (gap141Cap:ℝ) :=
  momentBlendGap_rational_separated pw991 (B:=(11/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1027 := cornerPower (2-qHi) (2-qLo) (512/7:ℚ) (59388349037068,59388349039789) (by decide +kernel)

private def gap142Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (15/1024:ℚ) pw1027.cert.values.hi

private theorem gap142 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((15/1024:ℚ):ℝ) (gap142Cap:ℝ) :=
  momentBlendGap_rational_separated pw1027 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100011111000 : Fin 3 → ℚ := ![(4125/16384:ℚ), (1199/4096:ℚ), (-7973679/8388608:ℚ)]

private def mixed_1100000000100011111000 : ℚ := (-17/2:ℚ)

private def form_1100000000100011111000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100011111000 mixed_1100000000100011111000

private theorem check_1100000000100011111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100011111000) (cross:=mixed_1100000000100011111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100011111000) (ps:=profiles) box_1100000000100011111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt226 pt233 pt234 pt235 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap141Cap) (gy:=gap142Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap141) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap142) hp (by decide +kernel) hx hy)

private def box_1100000000100011111001 : RayRectangle := box_110000000010001111100.half false true

private def box_11000000001000111110010 : RayRectangle := box_1100000000100011111001.half true false

private def pw1028 := cornerPower qLo qHi (29/2048:ℚ) (11735786114,11735786117) (by decide +kernel)

private def pw1029 := cornerPower qLo qHi (33533013/33554432:ℚ) (9989884503766,9989884503769) (by decide +kernel)

private def pw1030 := cornerPower qLo qHi (496555/33554432:ℚ) (12585292158,12585292162) (by decide +kernel)

private def pw1031 := cornerPower qLo qHi (1495979/33554432:ℚ) (72275980103,72275980108) (by decide +kernel)

private def pw1032 := cornerPower qLo qHi (31583317/33554432:ℚ) (9085062609426,9085062609435) (by decide +kernel)

private def pt236 : CornerPoint qLo qHi := ⟨pw1018,pw1028,![pw1029,pw1030,pw1031,pw1032]⟩

private def pw1033 := cornerPower qLo qHi (4193389/4194304:ℚ) (9996542577380,9996542577383) (by decide +kernel)

private def pw1034 := cornerPower qLo qHi (60307/4194304:ℚ) (12023640417,12023640421) (by decide +kernel)

private def pw1035 := cornerPower qLo qHi (189331/4194304:ℚ) (73710769361,73710769366) (by decide +kernel)

private def pw1036 := cornerPower qLo qHi (3945581/4194304:ℚ) (9076552500162,9076552500171) (by decide +kernel)

private def pt237 : CornerPoint qLo qHi := ⟨pw982,pw1028,![pw1033,pw1034,pw1035,pw1036]⟩

private def pw1037 := cornerPower (2-qHi) (2-qLo) (1024/45:ℚ) (36579871757868,36579871759089) (by decide +kernel)

private def gap143Cap : ℚ := cornerBlendUpper qHi (45/1024:ℚ) (23/512:ℚ) pw1037.cert.values.hi

private theorem gap143 : MomentBlendGap criticalQ ((45/1024:ℚ):ℝ) ((23/512:ℚ):ℝ) (gap143Cap:ℝ) :=
  momentBlendGap_rational_separated pw1037 (B:=(45/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1038 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap144Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (29/2048:ℚ) pw1027.cert.values.hi

private theorem gap144 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((29/2048:ℚ):ℝ) (gap144Cap:ℝ) :=
  momentBlendGap_rational_separated pw1027 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000111110010 : Fin 3 → ℚ := ![(4257/16384:ℚ), (595/2048:ℚ), (-7976397/8388608:ℚ)]

private def mixed_11000000001000111110010 : ℚ := (-17/2:ℚ)

private def form_11000000001000111110010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000111110010 mixed_11000000001000111110010

private theorem check_11000000001000111110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000111110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000111110010) (cross:=mixed_11000000001000111110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000111110010) (ps:=profiles) box_11000000001000111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt234 pt236 pt228 pt237 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap143Cap) (gy:=gap144Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap143) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap144) hp (by decide +kernel) hx hy)

private def box_11000000001000111110011 : RayRectangle := box_1100000000100011111001.half true true

private theorem check_11000000001000111110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000111110011 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001000111110011) (main:=2) ![⟨(71890804271,71890804276),
    (1607513895608,1607513895665),
    (1628314869340,1628314869397)⟩,⟨(12058102634,12058102637),
    (828789309091,828789309132),
    (845389196257,845389196298)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9083623310301,9083623310310),
    (9647102737018,9647102737027),
    (9655889918617,9655889918626)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100011111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011111001 :=
  adaptiveCornerCheck_split box_1100000000100011111001 true check_11000000001000111110010 check_11000000001000111110011

private theorem check_110000000010001111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001111100 :=
  adaptiveCornerCheck_split box_110000000010001111100 false check_1100000000100011111000 check_1100000000100011111001

private def box_110000000010001111101 : RayRectangle := box_11000000001000111110.half true true

private def box_1100000000100011111010 : RayRectangle := box_110000000010001111101.half false false

private def box_11000000001000111110100 : RayRectangle := box_1100000000100011111010.half true false

private def pw1039 := cornerPower qLo qHi (31/2048:ℚ) (13044233302,13044233306) (by decide +kernel)

private def pw1040 := cornerPower qLo qHi (33536285/33554432:ℚ) (9991429518304,9991429518307) (by decide +kernel)

private def pw1041 := cornerPower qLo qHi (526051/33554432:ℚ) (13790602502,13790602505) (by decide +kernel)

private def pw1042 := cornerPower qLo qHi (1459939/33554432:ℚ) (69535725401,69535725406) (by decide +kernel)

private def pw1043 := cornerPower qLo qHi (31586589/33554432:ℚ) (9086554426697,9086554426706) (by decide +kernel)

private def pt238 : CornerPoint qLo qHi := ⟨pw967,pw1039,![pw1040,pw1041,pw1042,pw1043]⟩

private def pw1044 := cornerPower qLo qHi (33550651/33554432:ℚ) (9998214082208,9998214082211) (by decide +kernel)

private def pw1045 := cornerPower qLo qHi (511685/33554432:ℚ) (13198476563,13198476566) (by decide +kernel)

private def pw1046 := cornerPower qLo qHi (1478341/33554432:ℚ) (70930013956,70930013961) (by decide +kernel)

private def pw1047 := cornerPower qLo qHi (31568187/33554432:ℚ) (9078165497939,9078165497948) (by decide +kernel)

private def pt239 : CornerPoint qLo qHi := ⟨pw1018,pw1039,![pw1044,pw1045,pw1046,pw1047]⟩

private def pw1048 := cornerPower (2-qHi) (2-qLo) (1024/15:ℚ) (57711902464583,57711902467185) (by decide +kernel)

private def gap145Cap : ℚ := cornerBlendUpper qHi (15/1024:ℚ) (31/2048:ℚ) pw1048.cert.values.hi

private theorem gap145 : MomentBlendGap criticalQ ((15/1024:ℚ):ℝ) ((31/2048:ℚ):ℝ) (gap145Cap:ℝ) :=
  momentBlendGap_rational_separated pw1048 (B:=(15/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001000111110100 : Fin 3 → ℚ := ![(4095/16384:ℚ), (2405/8192:ℚ), (-996723/1048576:ℚ)]

private def mixed_11000000001000111110100 : ℚ := (-67/8:ℚ)

private def form_11000000001000111110100 : CornerBilinear := cornerBilinearOf 2 shift_11000000001000111110100 mixed_11000000001000111110100

private theorem check_11000000001000111110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000111110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001000111110100) (cross:=mixed_11000000001000111110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001000111110100) (ps:=profiles) box_11000000001000111110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt233 pt238 pt235 pt239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap141Cap) (gy:=gap145Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap141) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap145) hp (by decide +kernel) hx hy)

private def box_11000000001000111110101 : RayRectangle := box_1100000000100011111010.half true true

private theorem check_11000000001000111110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000111110101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001000111110101) (main:=2) ![(6817/1048576:ℚ), (321/262144:ℚ), (1:ℚ)] ![(3723/524288:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100011111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011111010 :=
  adaptiveCornerCheck_split box_1100000000100011111010 true check_11000000001000111110100 check_11000000001000111110101

private def box_1100000000100011111011 : RayRectangle := box_110000000010001111101.half false true

private theorem check_1100000000100011111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011111011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000100011111011) (main:=2) ![(7067/1048576:ℚ), (609/524288:ℚ), (1:ℚ)] ![(7709/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010001111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001111101 :=
  adaptiveCornerCheck_split box_110000000010001111101 false check_1100000000100011111010 check_1100000000100011111011

private theorem check_11000000001000111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000111110 :=
  adaptiveCornerCheck_split box_11000000001000111110 true check_110000000010001111100 check_110000000010001111101

private def box_11000000001000111111 : RayRectangle := box_1100000000100011111.half false true

private theorem check_11000000001000111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000111111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001000111111) (main:=2) ![(915/131072:ℚ), (1091/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011111 :=
  adaptiveCornerCheck_split box_1100000000100011111 false check_11000000001000111110 check_11000000001000111111

private theorem check_110000000010001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001111 :=
  adaptiveCornerCheck_split box_110000000010001111 true check_1100000000100011110 check_1100000000100011111

private theorem check_11000000001000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000111 :=
  adaptiveCornerCheck_split box_11000000001000111 false check_110000000010001110 check_110000000010001111

private theorem check_1100000000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100011 :=
  adaptiveCornerCheck_split box_1100000000100011 true check_11000000001000110 check_11000000001000111

private theorem check_110000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010001 :=
  adaptiveCornerCheck_split box_110000000010001 false check_1100000000100010 check_1100000000100011

private theorem check_11000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_split box_11000000001000 true check_110000000010000 check_110000000010001

private def box_11000000001001 : RayRectangle := box_1100000000100.half false true

private def box_110000000010010 : RayRectangle := box_11000000001001.half true false

private def box_1100000000100100 : RayRectangle := box_110000000010010.half true false

private def box_11000000001001000 : RayRectangle := box_1100000000100100.half false false

private def pw1049 := cornerPower qLo qHi (33376199/33554432:ℚ) (9915941530250,9915941530253) (by decide +kernel)

private def pw1050 := cornerPower qLo qHi (309305/33554432:ℚ) (5943278028,5943278031) (by decide +kernel)

private def pw1051 := cornerPower qLo qHi (1751097/33554432:ℚ) (92764367062,92764367067) (by decide +kernel)

private def pw1052 := cornerPower qLo qHi (31672263/33554432:ℚ) (9125648309253,9125648309262) (by decide +kernel)

private def pt240 : CornerPoint qLo qHi := ⟨pw268,pw315,![pw1049,pw1050,pw1051,pw1052]⟩

private def pw1053 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw1054 := cornerPower qLo qHi (16691003/16777216:ℚ) (9918676106249,9918676106253) (by decide +kernel)

private def pw1055 := cornerPower qLo qHi (86213/16777216:ℚ) (2353897930,2353897933) (by decide +kernel)

private def pw1056 := cornerPower qLo qHi (1003717/16777216:ℚ) (115191042631,115191042637) (by decide +kernel)

private def pw1057 := cornerPower qLo qHi (15773499/16777216:ℚ) (9068509600774,9068509600783) (by decide +kernel)

private def pt241 : CornerPoint qLo qHi := ⟨pw1053,pw3,![pw1054,pw1055,pw1056,pw1057]⟩

private def pw1058 := cornerPower qLo qHi (16734171/16777216:ℚ) (9959365429945,9959365429948) (by decide +kernel)

private def pw1059 := cornerPower qLo qHi (108581/16777216:ℚ) (3392898605,3392898608) (by decide +kernel)

private def pw1060 := cornerPower qLo qHi (960549/16777216:ℚ) (107438266495,107438266501) (by decide +kernel)

private def pw1061 := cornerPower qLo qHi (15751131/16777216:ℚ) (9048135717236,9048135717246) (by decide +kernel)

private def pt242 : CornerPoint qLo qHi := ⟨pw1053,pw315,![pw1058,pw1059,pw1060,pw1061]⟩

private def gap146Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw281.cert.values.hi

private theorem gap146 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap146Cap:ℝ) :=
  momentBlendGap_rational_separated pw281 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap147Cap : ℚ := 4*(pw330.cert.values.hi)

private theorem gap147 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap147Cap:ℝ) :=
  momentBlendGap_rational_uniform pw330 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001000 : Fin 3 → ℚ := ![(22071/65536:ℚ), (15691/65536:ℚ), (-1999535/2097152:ℚ)]

private def mixed_11000000001001000 : ℚ := (-5213/512:ℚ)

private def form_11000000001001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001000 mixed_11000000001001000

private theorem check_11000000001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001000) (cross:=mixed_11000000001001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001000) (ps:=profiles) box_11000000001001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt240 pt241 pt242 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap146Cap) (gy:=gap147Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap146) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap147) hp (by decide +kernel) hx hy)

private def box_11000000001001001 : RayRectangle := box_1100000000100100.half false true

private def box_110000000010010010 : RayRectangle := box_11000000001001001.half true false

private def pw1062 := cornerPower qLo qHi (33425589/33554432:ℚ) (9939208669441,9939208669444) (by decide +kernel)

private def pw1063 := cornerPower qLo qHi (194379/33554432:ℚ) (2846292450,2846292453) (by decide +kernel)

private def pw1064 := cornerPower qLo qHi (1963851/33554432:ℚ) (111252472514,111252472521) (by decide +kernel)

private def pw1065 := cornerPower qLo qHi (31525045/33554432:ℚ) (9058509546958,9058509546967) (by decide +kernel)

private def pt243 : CornerPoint qLo qHi := ⟨pw1053,pw330,![pw1062,pw1063,pw1064,pw1065]⟩

private def pw1066 := cornerPower qLo qHi (8375707/8388608:ℚ) (9975635526563,9975635526566) (by decide +kernel)

private def pw1067 := cornerPower qLo qHi (29285/8388608:ℚ) (1275487867,1275487871) (by decide +kernel)

private def pw1068 := cornerPower qLo qHi (537189/8388608:ℚ) (128306227774,128306227781) (by decide +kernel)

private def pw1069 := cornerPower qLo qHi (7835035/8388608:ℚ) (8974443156903,8974443156912) (by decide +kernel)

private def pt244 : CornerPoint qLo qHi := ⟨pw65,pw330,![pw1066,pw1067,pw1068,pw1069]⟩

private def pw1070 := cornerPower (2-qHi) (2-qLo) (128/7:ℚ) (33405946333373,33405946334411) (by decide +kernel)

private def gap148Cap : ℚ := cornerBlendUpper qHi (7/128:ℚ) (1/16:ℚ) pw1070.cert.values.hi

private theorem gap148 : MomentBlendGap criticalQ ((7/128:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap148Cap:ℝ) :=
  momentBlendGap_rational_separated pw1070 (B:=(7/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap149Cap : ℚ := 4*(pw340.cert.values.hi)

private theorem gap149 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap149Cap:ℝ) :=
  momentBlendGap_rational_uniform pw340 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010010 : Fin 3 → ℚ := ![(28695/65536:ℚ), (3521/8192:ℚ), (-2011127/2097152:ℚ)]

private def mixed_110000000010010010 : ℚ := (-3557/256:ℚ)

private def form_110000000010010010 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010010 mixed_110000000010010010

private theorem check_110000000010010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010010) (cross:=mixed_110000000010010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010010) (ps:=profiles) box_110000000010010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt241 pt243 pt62 pt244 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw145,pw71] (by decide +kernel) (gx:=gap148Cap) (gy:=gap149Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap148) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap149) hp (by decide +kernel) hx hy)

private def box_110000000010010011 : RayRectangle := box_11000000001001001.half true true

private def box_1100000000100100110 : RayRectangle := box_110000000010010011.half false false

private def pw1071 := cornerPower qLo qHi (15/256:ℚ) (111452677240,111452677246) (by decide +kernel)

private def pw1072 := cornerPower qLo qHi (16732921/16777216:ℚ) (9958186339876,9958186339879) (by decide +kernel)

private def pw1073 := cornerPower qLo qHi (77063/16777216:ℚ) (1970413631,1970413634) (by decide +kernel)

private def pw1074 := cornerPower qLo qHi (1027335/16777216:ℚ) (119516565735,119516565741) (by decide +kernel)

private def pw1075 := cornerPower qLo qHi (15717113/16777216:ℚ) (9017182868283,9017182868293) (by decide +kernel)

private def pt245 : CornerPoint qLo qHi := ⟨pw1071,pw330,![pw1072,pw1073,pw1074,pw1075]⟩

private def pw1076 := cornerPower qLo qHi (33510203/33554432:ℚ) (9979116238492,9979116238495) (by decide +kernel)

private def pw1077 := cornerPower qLo qHi (175301/33554432:ℚ) (2416407958,2416407961) (by decide +kernel)

private def pw1078 := cornerPower qLo qHi (2010309/33554432:ℚ) (115452629608,115452629615) (by decide +kernel)

private def pw1079 := cornerPower qLo qHi (31413051/33554432:ℚ) (9007557332037,9007557332046) (by decide +kernel)

private def pt246 : CornerPoint qLo qHi := ⟨pw1071,pw315,![pw1076,pw1077,pw1078,pw1079]⟩

private def gap150Cap : ℚ := cornerBlendUpper qHi (7/128:ℚ) (15/256:ℚ) pw1070.cert.values.hi

private theorem gap150 : MomentBlendGap criticalQ ((7/128:ℚ):ℝ) ((15/256:ℚ):ℝ) (gap150Cap:ℝ) :=
  momentBlendGap_rational_separated pw1070 (B:=(7/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap151Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (1/256:ℚ) pw341.cert.values.hi

private theorem gap151 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap151Cap:ℝ) :=
  momentBlendGap_rational_separated pw341 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100100110 : Fin 3 → ℚ := ![(26891/65536:ℚ), (12527/32768:ℚ), (-8032295/8388608:ℚ)]

private def mixed_1100000000100100110 : ℚ := (-201/16:ℚ)

private def form_1100000000100100110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100100110 mixed_1100000000100100110

private theorem check_1100000000100100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100100110) (cross:=mixed_1100000000100100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100100110) (ps:=profiles) box_1100000000100100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt243 pt242 pt245 pt246 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap150Cap) (gy:=gap151Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap150) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap151) hp (by decide +kernel) hx hy)

private def box_1100000000100100111 : RayRectangle := box_110000000010010011.half false true

private theorem check_1100000000100100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000100100111) (main:=2) ![(5599/524288:ℚ), (3/65536:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010011 :=
  adaptiveCornerCheck_split box_110000000010010011 false check_1100000000100100110 check_1100000000100100111

private theorem check_11000000001001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001001 :=
  adaptiveCornerCheck_split box_11000000001001001 true check_110000000010010010 check_110000000010010011

private theorem check_1100000000100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100100 :=
  adaptiveCornerCheck_split box_1100000000100100 false check_11000000001001000 check_11000000001001001

private def box_1100000000100101 : RayRectangle := box_110000000010010.half true true

private def box_11000000001001010 : RayRectangle := box_1100000000100101.half false false

private def box_110000000010010100 : RayRectangle := box_11000000001001010.half false false

private def pw1080 := cornerPower qLo qHi (13/256:ℚ) (88835878933,88835878939) (by decide +kernel)

private def pw1081 := cornerPower qLo qHi (16711805/16777216:ℚ) (9938275995151,9938275995155) (by decide +kernel)

private def pw1082 := cornerPower qLo qHi (130947/16777216:ℚ) (4565564167,4565564170) (by decide +kernel)

private def pw1083 := cornerPower qLo qHi (917379/16777216:ℚ) (99886347894,99886347900) (by decide +kernel)

private def pw1084 := cornerPower qLo qHi (15794301/16777216:ℚ) (9087472267508,9087472267517) (by decide +kernel)

private def pt247 : CornerPoint qLo qHi := ⟨pw1080,pw315,![pw1081,pw1082,pw1083,pw1084]⟩

private def pw1085 := cornerPower qLo qHi (33503981/33554432:ℚ) (9976179667971,9976179667974) (by decide +kernel)

private def pw1086 := cornerPower qLo qHi (312595/33554432:ℚ) (6043786121,6043786125) (by decide +kernel)

private def pw1087 := cornerPower qLo qHi (1754387/33554432:ℚ) (93040758380,93040758386) (by decide +kernel)

private def pw1088 := cornerPower qLo qHi (31537901/33554432:ℚ) (9064365231614,9064365231623) (by decide +kernel)

private def pt248 : CornerPoint qLo qHi := ⟨pw1080,pw162,![pw1085,pw1086,pw1087,pw1088]⟩

private def gap152Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (13/256:ℚ) pw281.cert.values.hi

private theorem gap152 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((13/256:ℚ):ℝ) (gap152Cap:ℝ) :=
  momentBlendGap_rational_separated pw281 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap153Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw331.cert.values.hi

private theorem gap153 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap153Cap:ℝ) :=
  momentBlendGap_rational_separated pw331 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010010100 : Fin 3 → ℚ := ![(2593/8192:ℚ), (4803/16384:ℚ), (-15983727/16777216:ℚ)]

private def mixed_110000000010010100 : ℚ := (-2619/256:ℚ)

private def form_110000000010010100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010010100 mixed_110000000010010100

private theorem check_110000000010010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010010100) (cross:=mixed_110000000010010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010010100) (ps:=profiles) box_110000000010010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt240 pt219 pt247 pt248 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap152Cap) (gy:=gap153Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap152) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap153) hp (by decide +kernel) hx hy)

private def box_110000000010010101 : RayRectangle := box_11000000001001010.half false true

private def box_1100000000100101010 : RayRectangle := box_110000000010010101.half true false

private def pw1089 := cornerPower qLo qHi (3/512:ℚ) (2898197679,2898197682) (by decide +kernel)

private def pw1090 := cornerPower qLo qHi (8366037/8388608:ℚ) (9957387417730,9957387417733) (by decide +kernel)

private def pw1091 := cornerPower qLo qHi (71723/8388608:ℚ) (5275306478,5275306481) (by decide +kernel)

private def pw1092 := cornerPower qLo qHi (448555/8388608:ℚ) (96411111601,96411111607) (by decide +kernel)

private def pw1093 := cornerPower qLo qHi (7890901/8388608:ℚ) (9076076688303,9076076688312) (by decide +kernel)

private def pt249 : CornerPoint qLo qHi := ⟨pw1080,pw1089,![pw1090,pw1091,pw1092,pw1093]⟩

private def pw1094 := cornerPower qLo qHi (1047197/1048576:ℚ) (9979163909657,9979163909660) (by decide +kernel)

private def pw1095 := cornerPower qLo qHi (7523/1048576:ℚ) (3994931864,3994931867) (by decide +kernel)

private def pw1096 := cornerPower qLo qHi (58723/1048576:ℚ) (103742600520,103742600526) (by decide +kernel)

private def pw1097 := cornerPower qLo qHi (983709/1048576:ℚ) (9037406338822,9037406338831) (by decide +kernel)

private def pt250 : CornerPoint qLo qHi := ⟨pw1053,pw1089,![pw1094,pw1095,pw1096,pw1097]⟩

private def pw1098 := cornerPower (2-qHi) (2-qLo) (256/13:ℚ) (34449397407573,34449397408670) (by decide +kernel)

private def gap154Cap : ℚ := cornerBlendUpper qHi (13/256:ℚ) (7/128:ℚ) pw1098.cert.values.hi

private theorem gap154 : MomentBlendGap criticalQ ((13/256:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap154Cap:ℝ) :=
  momentBlendGap_rational_separated pw1098 (B:=(13/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap155Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (3/512:ℚ) pw331.cert.values.hi

private theorem gap155 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((3/512:ℚ):ℝ) (gap155Cap:ℝ) :=
  momentBlendGap_rational_separated pw331 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100101010 : Fin 3 → ℚ := ![(5913/16384:ℚ), (5371/16384:ℚ), (-8010413/8388608:ℚ)]

private def mixed_1100000000100101010 : ℚ := (-89/8:ℚ)

private def form_1100000000100101010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100101010 mixed_1100000000100101010

private theorem check_1100000000100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100101010) (cross:=mixed_1100000000100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100101010) (ps:=profiles) box_1100000000100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt247 pt249 pt242 pt250 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap154Cap) (gy:=gap155Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap154) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap155) hp (by decide +kernel) hx hy)

private def box_1100000000100101011 : RayRectangle := box_110000000010010101.half true true

private def box_11000000001001010110 : RayRectangle := box_1100000000100101011.half false false

private def pw1099 := cornerPower qLo qHi (27/512:ℚ) (94311922671,94311922676) (by decide +kernel)

private def pw1100 := cornerPower qLo qHi (33487559/33554432:ℚ) (9968430579512,9968430579515) (by decide +kernel)

private def pw1101 := cornerPower qLo qHi (263481/33554432:ℚ) (4609491336,4609491340) (by decide +kernel)

private def pw1102 := cornerPower qLo qHi (1836345/33554432:ℚ) (100023320306,100023320312) (by decide +kernel)

private def pw1103 := cornerPower qLo qHi (31521479/33554432:ℚ) (9056885543338,9056885543348) (by decide +kernel)

private def pt251 : CornerPoint qLo qHi := ⟨pw1099,pw1089,![pw1100,pw1101,pw1102,pw1103]⟩

private def pw1104 := cornerPower qLo qHi (16764033/16777216:ℚ) (9987548733897,9987548733900) (by decide +kernel)

private def pw1105 := cornerPower qLo qHi (144255/16777216:ℚ) (5322539093,5322539097) (by decide +kernel)

private def pw1106 := cornerPower qLo qHi (897919/16777216:ℚ) (96548947843,96548947849) (by decide +kernel)

private def pw1107 := cornerPower qLo qHi (15748225/16777216:ℚ) (9045490029843,9045490029853) (by decide +kernel)

private def pt252 : CornerPoint qLo qHi := ⟨pw1099,pw162,![pw1104,pw1105,pw1106,pw1107]⟩

private def gap156Cap : ℚ := cornerBlendUpper qHi (13/256:ℚ) (27/512:ℚ) pw1098.cert.values.hi

private theorem gap156 : MomentBlendGap criticalQ ((13/256:ℚ):ℝ) ((27/512:ℚ):ℝ) (gap156Cap:ℝ) :=
  momentBlendGap_rational_separated pw1098 (B:=(13/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1108 := cornerPower (2-qHi) (2-qLo) (512/3:ℚ) (84416125864086,84416125868715) (by decide +kernel)

private def gap157Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (1/128:ℚ) pw1108.cert.values.hi

private theorem gap157 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap157Cap:ℝ) :=
  momentBlendGap_rational_separated pw1108 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001010110 : Fin 3 → ℚ := ![(11379/32768:ℚ), (10459/32768:ℚ), (-16011319/16777216:ℚ)]

private def mixed_11000000001001010110 : ℚ := (-337/32:ℚ)

private def form_11000000001001010110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001010110 mixed_11000000001001010110

private theorem check_11000000001001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001010110) (cross:=mixed_11000000001001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001010110) (ps:=profiles) box_11000000001001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt249 pt248 pt251 pt252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap156Cap) (gy:=gap157Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap156) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap157) hp (by decide +kernel) hx hy)

private def box_11000000001001010111 : RayRectangle := box_1100000000100101011.half false true

private def pw1109 := cornerPower qLo qHi (33551507/33554432:ℚ) (9998618394995,9998618394998) (by decide +kernel)

private def pw1110 := cornerPower qLo qHi (265069/33554432:ℚ) (4653601376,4653601379) (by decide +kernel)

private def pw1111 := cornerPower qLo qHi (1837933/33554432:ℚ) (100160448355,100160448362) (by decide +kernel)

private def pw1112 := cornerPower qLo qHi (31454355/33554432:ℚ) (9026336440708,9026336440717) (by decide +kernel)

private def pt253 : CornerPoint qLo qHi := ⟨pw1053,pw162,![pw1109,pw1110,pw1111,pw1112]⟩

private def pw1113 := cornerPower (2-qHi) (2-qLo) (512/27:ℚ) (33913998157663,33913998158730) (by decide +kernel)

private def gap158Cap : ℚ := cornerBlendUpper qHi (27/512:ℚ) (7/128:ℚ) pw1113.cert.values.hi

private theorem gap158 : MomentBlendGap criticalQ ((27/512:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap158Cap:ℝ) :=
  momentBlendGap_rational_separated pw1113 (B:=(27/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001010111 : Fin 3 → ℚ := ![(12111/32768:ℚ), (11053/32768:ℚ), (-16031083/16777216:ℚ)]

private def mixed_11000000001001010111 : ℚ := (-87/8:ℚ)

private def form_11000000001001010111 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001010111 mixed_11000000001001010111

private theorem check_11000000001001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001010111) (cross:=mixed_11000000001001010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001010111) (ps:=profiles) box_11000000001001010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt251 pt252 pt250 pt253 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap158Cap) (gy:=gap157Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap158) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap157) hp (by decide +kernel) hx hy)

private theorem check_1100000000100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101011 :=
  adaptiveCornerCheck_split box_1100000000100101011 false check_11000000001001010110 check_11000000001001010111

private theorem check_110000000010010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010101 :=
  adaptiveCornerCheck_split box_110000000010010101 true check_1100000000100101010 check_1100000000100101011

private theorem check_11000000001001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001010 :=
  adaptiveCornerCheck_split box_11000000001001010 false check_110000000010010100 check_110000000010010101

private def box_11000000001001011 : RayRectangle := box_1100000000100101.half false true

private def box_110000000010010110 : RayRectangle := box_11000000001001011.half false false

private def box_1100000000100101100 : RayRectangle := box_110000000010010110.half true false

private def box_11000000001001011000 : RayRectangle := box_1100000000100101100.half false false

private def pw1114 := cornerPower qLo qHi (29/512:ℚ) (105622075034,105622075041) (by decide +kernel)

private def pw1115 := cornerPower qLo qHi (33489645/33554432:ℚ) (9969414782105,9969414782108) (by decide +kernel)

private def pw1116 := cornerPower qLo qHi (195859/33554432:ℚ) (2880717608,2880717611) (by decide +kernel)

private def pw1117 := cornerPower qLo qHi (1965331/33554432:ℚ) (111385388602,111385388609) (by decide +kernel)

private def pw1118 := cornerPower qLo qHi (31458029/33554432:ℚ) (9028007545609,9028007545618) (by decide +kernel)

private def pt254 : CornerPoint qLo qHi := ⟨pw1114,pw315,![pw1115,pw1116,pw1117,pw1118]⟩

private def pw1119 := cornerPower qLo qHi (33532359/33554432:ℚ) (9989575700309,9989575700312) (by decide +kernel)

private def pw1120 := cornerPower qLo qHi (218681/33554432:ℚ) (3430590723,3430590726) (by decide +kernel)

private def pw1121 := cornerPower qLo qHi (1922617/33554432:ℚ) (107572941392,107572941398) (by decide +kernel)

private def pw1122 := cornerPower qLo qHi (31435207/33554432:ℚ) (9017628894174,9017628894183) (by decide +kernel)

private def pt255 : CornerPoint qLo qHi := ⟨pw1114,pw1089,![pw1119,pw1120,pw1121,pw1122]⟩

private def gap159Cap : ℚ := cornerBlendUpper qHi (7/128:ℚ) (29/512:ℚ) pw1070.cert.values.hi

private theorem gap159 : MomentBlendGap criticalQ ((7/128:ℚ):ℝ) ((29/512:ℚ):ℝ) (gap159Cap:ℝ) :=
  momentBlendGap_rational_separated pw1070 (B:=(7/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001001011000 : Fin 3 → ℚ := ![(12969/32768:ℚ), (5931/16384:ℚ), (-8026415/8388608:ℚ)]

private def mixed_11000000001001011000 : ℚ := (-47/4:ℚ)

private def form_11000000001001011000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001001011000 mixed_11000000001001011000

private theorem check_11000000001001011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001011000) (cross:=mixed_11000000001001011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001011000) (ps:=profiles) box_11000000001001011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt242 pt250 pt254 pt255 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap159Cap) (gy:=gap155Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap159) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap155) hp (by decide +kernel) hx hy)

private def box_11000000001001011001 : RayRectangle := box_1100000000100101100.half false true

private theorem check_11000000001001011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001001011001) (main:=2) ![(10607/1048576:ℚ), (147/1048576:ℚ), (1:ℚ)] ![(11741/1048576:ℚ), (307/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101100 :=
  adaptiveCornerCheck_split box_1100000000100101100 false check_11000000001001011000 check_11000000001001011001

private def box_1100000000100101101 : RayRectangle := box_110000000010010110.half true true

private theorem check_1100000000100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000100101101) (main:=2) ![(2507/262144:ℚ), (281/1048576:ℚ), (1:ℚ)] ![(11741/1048576:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010110 :=
  adaptiveCornerCheck_split box_110000000010010110 true check_1100000000100101100 check_1100000000100101101

private def box_110000000010010111 : RayRectangle := box_11000000001001011.half false true

private theorem check_110000000010010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010010111) (main:=2) ![(5599/524288:ℚ), (147/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001011 :=
  adaptiveCornerCheck_split box_11000000001001011 false check_110000000010010110 check_110000000010010111

private theorem check_1100000000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100101 :=
  adaptiveCornerCheck_split box_1100000000100101 false check_11000000001001010 check_11000000001001011

private theorem check_110000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010010 :=
  adaptiveCornerCheck_split box_110000000010010 true check_1100000000100100 check_1100000000100101

private def box_110000000010011 : RayRectangle := box_11000000001001.half true true

private def box_1100000000100110 : RayRectangle := box_110000000010011.half false false

private def box_11000000001001100 : RayRectangle := box_1100000000100110.half true false

private def box_110000000010011000 : RayRectangle := box_11000000001001100.half false false

private def box_1100000000100110000 : RayRectangle := box_110000000010011000.half true false

private def pw1123 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw1124 := cornerPower qLo qHi (16745929/16777216:ℚ) (9970458944193,9970458944196) (by decide +kernel)

private def pw1125 := cornerPower qLo qHi (195127/16777216:ℚ) (8591016063,8591016066) (by decide +kernel)

private def pw1126 := cornerPower qLo qHi (817719/16777216:ℚ) (83242602428,83242602433) (by decide +kernel)

private def pw1127 := cornerPower qLo qHi (15795657/16777216:ℚ) (9088708876142,9088708876151) (by decide +kernel)

private def pt256 : CornerPoint qLo qHi := ⟨pw268,pw1123,![pw1124,pw1125,pw1126,pw1127]⟩

private def pw1128 := cornerPower qLo qHi (16771567/16777216:ℚ) (9994663851626,9994663851629) (by decide +kernel)

private def pw1129 := cornerPower qLo qHi (169489/16777216:ℚ) (6871999236,6871999240) (by decide +kernel)

private def pw1130 := cornerPower qLo qHi (857617/16777216:ℚ) (89771276707,89771276713) (by decide +kernel)

private def pw1131 := cornerPower qLo qHi (15755759/16777216:ℚ) (9052349741417,9052349741426) (by decide +kernel)

private def pt257 : CornerPoint qLo qHi := ⟨pw1080,pw1123,![pw1128,pw1129,pw1130,pw1131]⟩

private def gap160Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw316.cert.values.hi

private theorem gap160 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap160Cap:ℝ) :=
  momentBlendGap_rational_separated pw316 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100110000 : Fin 3 → ℚ := ![(10245/32768:ℚ), (9813/32768:ℚ), (-15984555/16777216:ℚ)]

private def mixed_1100000000100110000 : ℚ := (-623/64:ℚ)

private def form_1100000000100110000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100110000 mixed_1100000000100110000

private theorem check_1100000000100110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100110000) (cross:=mixed_1100000000100110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100110000) (ps:=profiles) box_1100000000100110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt219 pt256 pt248 pt257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap152Cap) (gy:=gap160Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap152) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap160) hp (by decide +kernel) hx hy)

private def box_1100000000100110001 : RayRectangle := box_110000000010011000.half true true

private def box_11000000001001100010 : RayRectangle := box_1100000000100110001.half false false

private def box_110000000010011000100 : RayRectangle := box_11000000001001100010.half true false

private def pw1132 := cornerPower qLo qHi (11/1024:ℚ) (7574532044,7574532048) (by decide +kernel)

private def pw1133 := cornerPower qLo qHi (33510577/33554432:ℚ) (9979292763822,9979292763826) (by decide +kernel)

private def pw1134 := cornerPower qLo qHi (404303/33554432:ℚ) (9086338717,9086338720) (by decide +kernel)

private def pw1135 := cornerPower qLo qHi (1616719/33554432:ℚ) (81737539861,81737539867) (by decide +kernel)

private def pw1136 := cornerPower qLo qHi (31577265/33554432:ℚ) (9082303532847,9082303532856) (by decide +kernel)

private def pt258 : CornerPoint qLo qHi := ⟨pw268,pw1132,![pw1133,pw1134,pw1135,pw1136]⟩

private def pw1137 := cornerPower qLo qHi (25/512:ℚ) (83481683694,83481683700) (by decide +kernel)

private def pw1138 := cornerPower qLo qHi (33517791/33554432:ℚ) (9982697945836,9982697945839) (by decide +kernel)

private def pw1139 := cornerPower qLo qHi (364321/33554432:ℚ) (7703933862,7703933865) (by decide +kernel)

private def pw1140 := cornerPower qLo qHi (1675041/33554432:ℚ) (86460065595,86460065600) (by decide +kernel)

private def pw1141 := cornerPower qLo qHi (31551711/33554432:ℚ) (9070657002442,9070657002451) (by decide +kernel)

private def pt259 : CornerPoint qLo qHi := ⟨pw1137,pw1123,![pw1138,pw1139,pw1140,pw1141]⟩

private def pw1142 := cornerPower qLo qHi (33536811/33554432:ℚ) (9991677899895,9991677899898) (by decide +kernel)

private def pw1143 := cornerPower qLo qHi (378069/33554432:ℚ) (8169766060,8169766063) (by decide +kernel)

private def pw1144 := cornerPower qLo qHi (1656021/33554432:ℚ) (84909205573,84909205578) (by decide +kernel)

private def pw1145 := cornerPower qLo qHi (31537963/33554432:ℚ) (9064393474920,9064393474929) (by decide +kernel)

private def pt260 : CornerPoint qLo qHi := ⟨pw1137,pw1132,![pw1142,pw1143,pw1144,pw1145]⟩

private def gap161Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (25/512:ℚ) pw281.cert.values.hi

private theorem gap161 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((25/512:ℚ):ℝ) (gap161Cap:ℝ) :=
  momentBlendGap_rational_separated pw281 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1146 := cornerPower (2-qHi) (2-qLo) (512/5:ℚ) (68288860636171,68288860639544) (by decide +kernel)

private def gap162Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (11/1024:ℚ) pw1146.cert.values.hi

private theorem gap162 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((11/1024:ℚ):ℝ) (gap162Cap:ℝ) :=
  momentBlendGap_rational_separated pw1146 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010011000100 : Fin 3 → ℚ := ![(9845/32768:ℚ), (4889/16384:ℚ), (-3994325/4194304:ℚ)]

private def mixed_110000000010011000100 : ℚ := (-301/32:ℚ)

private def form_110000000010011000100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010011000100 mixed_110000000010011000100

private theorem check_110000000010011000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010011000100) (cross:=mixed_110000000010011000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010011000100) (ps:=profiles) box_110000000010011000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt256 pt258 pt259 pt260 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap161Cap) (gy:=gap162Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap161) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap162) hp (by decide +kernel) hx hy)

private def box_110000000010011000101 : RayRectangle := box_11000000001001100010.half true true

private def box_1100000000100110001010 : RayRectangle := box_110000000010011000101.half false false

private def pw1147 := cornerPower qLo qHi (49/1024:ℚ) (80850899971,80850899976) (by decide +kernel)

private def pw1148 := cornerPower qLo qHi (16761883/16777216:ℚ) (9985518614576,9985518614579) (by decide +kernel)

private def pw1149 := cornerPower qLo qHi (195557/16777216:ℚ) (8621041847,8621041850) (by decide +kernel)

private def pw1150 := cornerPower qLo qHi (818149/16777216:ℚ) (83311992253,83311992258) (by decide +kernel)

private def pw1151 := cornerPower qLo qHi (15778843/16777216:ℚ) (9073379683588,9073379683597) (by decide +kernel)

private def pt261 : CornerPoint qLo qHi := ⟨pw1147,pw1132,![pw1148,pw1149,pw1150,pw1151]⟩

private def pw1152 := cornerPower qLo qHi (33542481/33554432:ℚ) (9994355465909,9994355465912) (by decide +kernel)

private def pw1153 := cornerPower qLo qHi (405167/33554432:ℚ) (9117134126,9117134129) (by decide +kernel)

private def pw1154 := cornerPower qLo qHi (1617583/33554432:ℚ) (81806784735,81806784740) (by decide +kernel)

private def pw1155 := cornerPower qLo qHi (31543633/33554432:ℚ) (9066976508167,9066976508176) (by decide +kernel)

private def pt262 : CornerPoint qLo qHi := ⟨pw1147,pw957,![pw1152,pw1153,pw1154,pw1155]⟩

private def gap163Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (49/1024:ℚ) pw281.cert.values.hi

private theorem gap163 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((49/1024:ℚ):ℝ) (gap163Cap:ℝ) :=
  momentBlendGap_rational_separated pw281 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1156 := cornerPower (2-qHi) (2-qLo) (1024/11:ℚ) (65640268713180,65640268716355) (by decide +kernel)

private def gap164Cap : ℚ := cornerBlendUpper qHi (11/1024:ℚ) (3/256:ℚ) pw1156.cert.values.hi

private theorem gap164 : MomentBlendGap criticalQ ((11/1024:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap164Cap:ℝ) :=
  momentBlendGap_rational_separated pw1156 (B:=(11/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100110001010 : Fin 3 → ℚ := ![(1203/4096:ℚ), (609/2048:ℚ), (-15973657/16777216:ℚ)]

private def mixed_1100000000100110001010 : ℚ := (-147/16:ℚ)

private def form_1100000000100110001010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100110001010 mixed_1100000000100110001010

private theorem check_1100000000100110001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100110001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100110001010) (cross:=mixed_1100000000100110001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100110001010) (ps:=profiles) box_1100000000100110001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt258 pt223 pt261 pt262 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap163Cap) (gy:=gap164Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap163) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap164) hp (by decide +kernel) hx hy)

private def box_1100000000100110001011 : RayRectangle := box_110000000010011000101.half false true

private theorem check_1100000000100110001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100110001011 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000100110001011) (main:=2) ![⟨(82162405661,82162405667),
    (1689618807584,1689618807641),
    (1709704882084,1709704882143)⟩,⟨(8127439668,8127439671),
    (705120074066,705120074103),
    (741938606226,741938606264)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9072421812254,9072421812263),
    (9641241459759,9641241459768),
    (9652961488704,9652961488714)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010011000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011000101 :=
  adaptiveCornerCheck_split box_110000000010011000101 false check_1100000000100110001010 check_1100000000100110001011

private theorem check_11000000001001100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001100010 :=
  adaptiveCornerCheck_split box_11000000001001100010 true check_110000000010011000100 check_110000000010011000101

private def box_11000000001001100011 : RayRectangle := box_1100000000100110001.half false true

private def box_110000000010011000110 : RayRectangle := box_11000000001001100011.half true false

private def box_1100000000100110001100 : RayRectangle := box_110000000010011000110.half false false

private def pw1157 := cornerPower qLo qHi (51/1024:ℚ) (86143427828,86143427834) (by decide +kernel)

private def pw1158 := cornerPower qLo qHi (33530537/33554432:ℚ) (9988715413236,9988715413239) (by decide +kernel)

private def pw1159 := cornerPower qLo qHi (351575/33554432:ℚ) (7281136404,7281136407) (by decide +kernel)

private def pw1160 := cornerPower qLo qHi (1695063/33554432:ℚ) (88103792832,88103792838) (by decide +kernel)

private def pw1161 := cornerPower qLo qHi (31531689/33554432:ℚ) (9061535599157,9061535599166) (by decide +kernel)

private def pt263 : CornerPoint qLo qHi := ⟨pw1157,pw1123,![pw1158,pw1159,pw1160,pw1161]⟩

private def pw1162 := cornerPower qLo qHi (33549711/33554432:ℚ) (9997770100818,9997770100821) (by decide +kernel)

private def pw1163 := cornerPower qLo qHi (365169/33554432:ℚ) (7732374455,7732374459) (by decide +kernel)

private def pw1164 := cornerPower qLo qHi (1675889/33554432:ℚ) (86529451181,86529451186) (by decide +kernel)

private def pw1165 := cornerPower qLo qHi (31518095/33554432:ℚ) (9055344524309,9055344524318) (by decide +kernel)

private def pt264 : CornerPoint qLo qHi := ⟨pw1157,pw1132,![pw1162,pw1163,pw1164,pw1165]⟩

private def pw1166 := cornerPower (2-qHi) (2-qLo) (512/25:ℚ) (35014755985120,35014755986250) (by decide +kernel)

private def gap165Cap : ℚ := cornerBlendUpper qHi (25/512:ℚ) (51/1024:ℚ) pw1166.cert.values.hi

private theorem gap165 : MomentBlendGap criticalQ ((25/512:ℚ):ℝ) ((51/1024:ℚ):ℝ) (gap165Cap:ℝ) :=
  momentBlendGap_rational_separated pw1166 (B:=(25/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000100110001100 : Fin 3 → ℚ := ![(2589/8192:ℚ), (633/2048:ℚ), (-15990075/16777216:ℚ)]

private def mixed_1100000000100110001100 : ℚ := (-77/8:ℚ)

private def form_1100000000100110001100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000100110001100 mixed_1100000000100110001100

private theorem check_1100000000100110001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100110001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100110001100) (cross:=mixed_1100000000100110001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100110001100) (ps:=profiles) box_1100000000100110001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt259 pt260 pt263 pt264 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap165Cap) (gy:=gap162Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap165) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap162) hp (by decide +kernel) hx hy)

private def box_1100000000100110001101 : RayRectangle := box_110000000010011000110.half false true

private theorem check_1100000000100110001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100110001101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000100110001101) (main:=2) ![(4317/524288:ℚ), (159/262144:ℚ), (1:ℚ)] ![(9361/1048576:ℚ), (801/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010011000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011000110 :=
  adaptiveCornerCheck_split box_110000000010011000110 false check_1100000000100110001100 check_1100000000100110001101

private def box_110000000010011000111 : RayRectangle := box_11000000001001100011.half true true

private theorem check_110000000010011000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010011000111) (main:=2) ![(8365/1048576:ℚ), (741/1048576:ℚ), (1:ℚ)] ![(9361/1048576:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001100011 :=
  adaptiveCornerCheck_split box_11000000001001100011 true check_110000000010011000110 check_110000000010011000111

private theorem check_1100000000100110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100110001 :=
  adaptiveCornerCheck_split box_1100000000100110001 false check_11000000001001100010 check_11000000001001100011

private theorem check_110000000010011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011000 :=
  adaptiveCornerCheck_split box_110000000010011000 true check_1100000000100110000 check_1100000000100110001

private def box_110000000010011001 : RayRectangle := box_11000000001001100.half false true

private def box_1100000000100110010 : RayRectangle := box_110000000010011001.half true false

private def box_11000000001001100100 : RayRectangle := box_1100000000100110010.half false false

private def box_110000000010011001000 : RayRectangle := box_11000000001001100100.half true false

private def pw1167 := cornerPower qLo qHi (9/1024:ℚ) (5510944619,5510944623) (by decide +kernel)

private def pw1168 := cornerPower qLo qHi (33523641/33554432:ℚ) (9985459601758,9985459601761) (by decide +kernel)

private def pw1169 := cornerPower qLo qHi (325703/33554432:ℚ) (6450366522,6450366525) (by decide +kernel)

private def pw1170 := cornerPower qLo qHi (1734727/33554432:ℚ) (91393649376,91393649382) (by decide +kernel)

private def pw1171 := cornerPower qLo qHi (31524793/33554432:ℚ) (9058394779292,9058394779301) (by decide +kernel)

private def pt265 : CornerPoint qLo qHi := ⟨pw1080,pw1167,![pw1168,pw1169,pw1170,pw1171]⟩

private def pw1172 := cornerPower qLo qHi (16774027/16777216:ℚ) (9996987483257,9996987483260) (by decide +kernel)

private def pw1173 := cornerPower qLo qHi (150645/16777216:ℚ) (5701038200,5701038203) (by decide +kernel)

private def pw1174 := cornerPower qLo qHi (887925/16777216:ℚ) (94851288950,94851288956) (by decide +kernel)

private def pw1175 := cornerPower qLo qHi (15741835/16777216:ℚ) (9039673435306,9039673435315) (by decide +kernel)

private def pt266 : CornerPoint qLo qHi := ⟨pw1099,pw1167,![pw1172,pw1173,pw1174,pw1175]⟩

private def gap166Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (9/1024:ℚ) pw316.cert.values.hi

private theorem gap166 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((9/1024:ℚ):ℝ) (gap166Cap:ℝ) :=
  momentBlendGap_rational_separated pw316 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010011001000 : Fin 3 → ℚ := ![(11307/32768:ℚ), (1313/4096:ℚ), (-16011499/16777216:ℚ)]

private def mixed_110000000010011001000 : ℚ := (-41/4:ℚ)

private def form_110000000010011001000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010011001000 mixed_110000000010011001000

private theorem check_110000000010011001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010011001000) (cross:=mixed_110000000010011001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010011001000) (ps:=profiles) box_110000000010011001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt248 pt265 pt252 pt266 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap156Cap) (gy:=gap166Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap156) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap166) hp (by decide +kernel) hx hy)

private def box_110000000010011001001 : RayRectangle := box_11000000001001100100.half true true

private theorem check_110000000010011001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011001001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010011001001) (main:=2) ![(4453/524288:ℚ), (269/524288:ℚ), (1:ℚ)] ![(9937/1048576:ℚ), (689/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001001100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001100100 :=
  adaptiveCornerCheck_split box_11000000001001100100 true check_110000000010011001000 check_110000000010011001001

private def box_11000000001001100101 : RayRectangle := box_1100000000100110010.half false true

private theorem check_11000000001001100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001100101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001001100101) (main:=2) ![(9461/1048576:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(5263/524288:ℚ), (689/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100110010 :=
  adaptiveCornerCheck_split box_1100000000100110010 false check_11000000001001100100 check_11000000001001100101

private def box_1100000000100110011 : RayRectangle := box_110000000010011001.half true true

private theorem check_1100000000100110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000100110011) (main:=2) ![(4453/524288:ℚ), (159/262144:ℚ), (1:ℚ)] ![(5263/524288:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011001 :=
  adaptiveCornerCheck_split box_110000000010011001 true check_1100000000100110010 check_1100000000100110011

private theorem check_11000000001001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001100 :=
  adaptiveCornerCheck_split box_11000000001001100 false check_110000000010011000 check_110000000010011001

private def box_11000000001001101 : RayRectangle := box_1100000000100110.half true true

private theorem check_11000000001001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000001001101) (main:=2) ![⟨(88835878933,88835878939),
    (1669361864012,1669361864069),
    (1826887690105,1826887690165)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8997875622734,8997875622744),
    (9582488958570,9582488958580),
    (9652961488704,9652961488714)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000000100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100110 :=
  adaptiveCornerCheck_split box_1100000000100110 true check_11000000001001100 check_11000000001001101

private def box_1100000000100111 : RayRectangle := box_110000000010011.half false true

private theorem check_1100000000100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000100111) (main:=2) ![(2507/262144:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011 :=
  adaptiveCornerCheck_split box_110000000010011 false check_1100000000100110 check_1100000000100111

private theorem check_11000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_split box_11000000001001 true check_110000000010010 check_110000000010011

private theorem check_1100000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 false check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def box_11000000001010 : RayRectangle := box_1100000000101.half false false

private def box_110000000010100 : RayRectangle := box_11000000001010.half true false

private def box_1100000000101000 : RayRectangle := box_110000000010100.half false false

private def box_11000000001010000 : RayRectangle := box_1100000000101000.half true false

private def box_110000000010100000 : RayRectangle := box_11000000001010000.half false false

private def pw1176 := cornerPower qLo qHi (16712273/16777216:ℚ) (9938717114488,9938717114491) (by decide +kernel)

private def pw1177 := cornerPower qLo qHi (392623/16777216:ℚ) (26021459995,26021459999) (by decide +kernel)

private def pw1178 := cornerPower qLo qHi (589231/16777216:ℚ) (49519489769,49519489773) (by decide +kernel)

private def pw1179 := cornerPower qLo qHi (15860305/16777216:ℚ) (9147736847083,9147736847092) (by decide +kernel)

private def pt267 : CornerPoint qLo qHi := ⟨pw122,pw903,![pw1176,pw1177,pw1178,pw1179]⟩

private def pw1180 := cornerPower qLo qHi (33423921/33554432:ℚ) (9938422562847,9938422562851) (by decide +kernel)

private def pw1181 := cornerPower qLo qHi (654799/33554432:ℚ) (19511098615,19511098619) (by decide +kernel)

private def pw1182 := cornerPower qLo qHi (1310159/33554432:ℚ) (58573042564,58573042569) (by decide +kernel)

private def pw1183 := cornerPower qLo qHi (31719985/33554432:ℚ) (9147451174450,9147451174458) (by decide +kernel)

private def pt268 : CornerPoint qLo qHi := ⟨pw912,pw136,![pw1180,pw1181,pw1182,pw1183]⟩

private def pw1184 := cornerPower qLo qHi (33489381/33554432:ℚ) (9969290221406,9969290221409) (by decide +kernel)

private def pw1185 := cornerPower qLo qHi (720411/33554432:ℚ) (22699370248,22699370252) (by decide +kernel)

private def pw1186 := cornerPower qLo qHi (1244699/33554432:ℚ) (54002896141,54002896146) (by decide +kernel)

private def pw1187 := cornerPower qLo qHi (31654373/33554432:ℚ) (9117479811301,9117479811310) (by decide +kernel)

private def pt269 : CornerPoint qLo qHi := ⟨pw912,pw903,![pw1184,pw1185,pw1186,pw1187]⟩

private def shift_110000000010100000 : Fin 3 → ℚ := ![(-23497/32768:ℚ), (-85775/65536:ℚ), (-15372095/16777216:ℚ)]

private def mixed_110000000010100000 : ℚ := (9539/256:ℚ)

private def form_110000000010100000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100000 mixed_110000000010100000

private theorem check_110000000010100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100000) (cross:=mixed_110000000010100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100000) (ps:=profiles) box_110000000010100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt192 pt267 pt268 pt269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap127Cap) (gy:=gap124Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap127) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap124) hp (by decide +kernel) hx hy)

private def box_110000000010100001 : RayRectangle := box_11000000001010000.half false true

private def box_1100000000101000010 : RayRectangle := box_110000000010100001.half true false

private def pw1188 := cornerPower qLo qHi (9/512:ℚ) (16532833861,16532833865) (by decide +kernel)

private def pw1189 := cornerPower qLo qHi (16728713/16777216:ℚ) (9954217429751,9954217429754) (by decide +kernel)

private def pw1190 := cornerPower qLo qHi (343415/16777216:ℚ) (21045334153,21045334157) (by decide +kernel)

private def pw1191 := cornerPower qLo qHi (638327/16777216:ℚ) (56216745132,56216745137) (by decide +kernel)

private def pw1192 := cornerPower qLo qHi (15843977/16777216:ℚ) (9132814975290,9132814975299) (by decide +kernel)

private def pt270 : CornerPoint qLo qHi := ⟨pw912,pw1188,![pw1189,pw1190,pw1191,pw1192]⟩

private def pw1193 := cornerPower qLo qHi (4189927/4194304:ℚ) (9983465044201,9983465044204) (by decide +kernel)

private def pw1194 := cornerPower qLo qHi (78105/4194304:ℚ) (18115272880,18115272883) (by decide +kernel)

private def pw1195 := cornerPower qLo qHi (168217/4194304:ℚ) (61113927561,61113927566) (by decide +kernel)

private def pw1196 := cornerPower qLo qHi (3952359/4194304:ℚ) (9101278201496,9101278201505) (by decide +kernel)

private def pt271 : CornerPoint qLo qHi := ⟨pw898,pw1188,![pw1193,pw1194,pw1195,pw1196]⟩

private def gap167Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (9/512:ℚ) pw163.cert.values.hi

private theorem gap167 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap167Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000010 : Fin 3 → ℚ := ![(2943/65536:ℚ), (-335/8192:ℚ), (-494229/524288:ℚ)]

private def mixed_1100000000101000010 : ℚ := (67/128:ℚ)

private def form_1100000000101000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000010 mixed_1100000000101000010

private theorem check_1100000000101000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000010) (cross:=mixed_1100000000101000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000010) (ps:=profiles) box_1100000000101000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt268 pt270 pt221 pt271 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap129Cap) (gy:=gap167Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap129) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap167) hp (by decide +kernel) hx hy)

private def box_1100000000101000011 : RayRectangle := box_110000000010100001.half true true

private def box_11000000001010000110 : RayRectangle := box_1100000000101000011.half false false

private def pw1197 := cornerPower qLo qHi (19/512:ℚ) (54036251293,54036251298) (by decide +kernel)

private def pw1198 := cornerPower qLo qHi (16744331/16777216:ℚ) (9968950985140,9968950985143) (by decide +kernel)

private def pw1199 := cornerPower qLo qHi (327797/16777216:ℚ) (19548657614,19548657618) (by decide +kernel)

private def pw1200 := cornerPower qLo qHi (655477/16777216:ℚ) (58629385174,58629385179) (by decide +kernel)

private def pw1201 := cornerPower qLo qHi (15826827/16777216:ℚ) (9117151575392,9117151575401) (by decide +kernel)

private def pt272 : CornerPoint qLo qHi := ⟨pw1197,pw1188,![pw1198,pw1199,pw1200,pw1201]⟩

private def pw1202 := cornerPower qLo qHi (8380275/8388608:ℚ) (9984260017090,9984260017093) (by decide +kernel)

private def pw1203 := cornerPower qLo qHi (172173/8388608:ℚ) (21135834310,21135834314) (by decide +kernel)

private def pw1204 := cornerPower qLo qHi (319629/8388608:ℚ) (56346755007,56346755012) (by decide +kernel)

private def pw1205 := cornerPower qLo qHi (7905139/8388608:ℚ) (9102046489162,9102046489171) (by decide +kernel)

private def pt273 : CornerPoint qLo qHi := ⟨pw1197,pw903,![pw1202,pw1203,pw1204,pw1205]⟩

private def gap168Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (19/512:ℚ) pw931.cert.values.hi

private theorem gap168 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((19/512:ℚ):ℝ) (gap168Cap:ℝ) :=
  momentBlendGap_rational_separated pw931 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1206 := cornerPower (2-qHi) (2-qLo) (512/9:ℚ) (53505965434068,53505965436376) (by decide +kernel)

private def gap169Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (5/256:ℚ) pw1206.cert.values.hi

private theorem gap169 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap169Cap:ℝ) :=
  momentBlendGap_rational_separated pw1206 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010000110 : Fin 3 → ℚ := ![(5879/32768:ℚ), (9507/32768:ℚ), (-15908613/16777216:ℚ)]

private def mixed_11000000001010000110 : ℚ := (-483/64:ℚ)

private def form_11000000001010000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010000110 mixed_11000000001010000110

private theorem check_11000000001010000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010000110) (cross:=mixed_11000000001010000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010000110) (ps:=profiles) box_11000000001010000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt270 pt269 pt272 pt273 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap168Cap) (gy:=gap169Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap168) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap169) hp (by decide +kernel) hx hy)

private def box_11000000001010000111 : RayRectangle := box_1100000000101000011.half false true

private def box_110000000010100001110 : RayRectangle := box_11000000001010000111.half true false

private def pw1207 := cornerPower qLo qHi (19/1024:ℚ) (18012083763,18012083767) (by decide +kernel)

private def pw1208 := cornerPower qLo qHi (33504943/33554432:ℚ) (9976633678118,9976633678121) (by decide +kernel)

private def pw1209 := cornerPower qLo qHi (672081/33554432:ℚ) (20333557689,20333557693) (by decide +kernel)

private def pw1210 := cornerPower qLo qHi (1294673/33554432:ℚ) (57479525545,57479525550) (by decide +kernel)

private def pw1211 := cornerPower qLo qHi (31637167/33554432:ℚ) (9109626172028,9109626172037) (by decide +kernel)

private def pt274 : CornerPoint qLo qHi := ⟨pw1197,pw1207,![pw1208,pw1209,pw1210,pw1211]⟩

private def pw1212 := cornerPower qLo qHi (33535943/33554432:ℚ) (9991268024271,9991268024274) (by decide +kernel)

private def pw1213 := cornerPower qLo qHi (641081/33554432:ℚ) (18867216477,18867216481) (by decide +kernel)

private def pw1214 := cornerPower qLo qHi (1329209/33554432:ℚ) (59928628631,59928628636) (by decide +kernel)

private def pw1215 := cornerPower qLo qHi (31602631/33554432:ℚ) (9093869833952,9093869833961) (by decide +kernel)

private def pt275 : CornerPoint qLo qHi := ⟨pw898,pw1207,![pw1212,pw1213,pw1214,pw1215]⟩

private def pw1216 := cornerPower (2-qHi) (2-qLo) (512/19:ℚ) (39239000164545,39239000165926) (by decide +kernel)

private def gap170Cap : ℚ := cornerBlendUpper qHi (19/512:ℚ) (5/128:ℚ) pw1216.cert.values.hi

private theorem gap170 : MomentBlendGap criticalQ ((19/512:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap170Cap:ℝ) :=
  momentBlendGap_rational_separated pw1216 (B:=(19/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap171Cap : ℚ := cornerBlendUpper qHi (9/512:ℚ) (19/1024:ℚ) pw1206.cert.values.hi

private theorem gap171 : MomentBlendGap criticalQ ((9/512:ℚ):ℝ) ((19/1024:ℚ):ℝ) (gap171Cap:ℝ) :=
  momentBlendGap_rational_separated pw1206 (B:=(9/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100001110 : Fin 3 → ℚ := ![(3221/16384:ℚ), (4777/16384:ℚ), (-7959097/8388608:ℚ)]

private def mixed_110000000010100001110 : ℚ := (-123/16:ℚ)

private def form_110000000010100001110 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100001110 mixed_110000000010100001110

private theorem check_110000000010100001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100001110) (cross:=mixed_110000000010100001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100001110) (ps:=profiles) box_110000000010100001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt272 pt274 pt271 pt275 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap170Cap) (gy:=gap171Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap170) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap171) hp (by decide +kernel) hx hy)

private def box_110000000010100001111 : RayRectangle := box_11000000001010000111.half true true

private def pw1217 := cornerPower qLo qHi (33552345/33554432:ℚ) (9999014211723,9999014211726) (by decide +kernel)

private def pw1218 := cornerPower qLo qHi (657447/33554432:ℚ) (19636304223,19636304226) (by decide +kernel)

private def pw1219 := cornerPower qLo qHi (1312807/33554432:ℚ) (58760787112,58760787117) (by decide +kernel)

private def pw1220 := cornerPower qLo qHi (31586265/33554432:ℚ) (9086406699928,9086406699936) (by decide +kernel)

private def pt276 : CornerPoint qLo qHi := ⟨pw898,pw903,![pw1217,pw1218,pw1219,pw1220]⟩

private def pw1221 := cornerPower (2-qHi) (2-qLo) (1024/19:ℚ) (52318666886042,52318666888269) (by decide +kernel)

private def gap172Cap : ℚ := cornerBlendUpper qHi (19/1024:ℚ) (5/256:ℚ) pw1221.cert.values.hi

private theorem gap172 : MomentBlendGap criticalQ ((19/1024:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap172Cap:ℝ) :=
  momentBlendGap_rational_separated pw1221 (B:=(19/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100001111 : Fin 3 → ℚ := ![(6423/32768:ℚ), (2441/8192:ℚ), (-15920189/16777216:ℚ)]

private def mixed_110000000010100001111 : ℚ := (-245/32:ℚ)

private def form_110000000010100001111 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100001111 mixed_110000000010100001111

private theorem check_110000000010100001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100001111) (cross:=mixed_110000000010100001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100001111) (ps:=profiles) box_110000000010100001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt274 pt273 pt275 pt276 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap170Cap) (gy:=gap172Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap170) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap172) hp (by decide +kernel) hx hy)

private theorem check_11000000001010000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000111 :=
  adaptiveCornerCheck_split box_11000000001010000111 true check_110000000010100001110 check_110000000010100001111

private theorem check_1100000000101000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000011 :=
  adaptiveCornerCheck_split box_1100000000101000011 false check_11000000001010000110 check_11000000001010000111

private theorem check_110000000010100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100001 :=
  adaptiveCornerCheck_split box_110000000010100001 true check_1100000000101000010 check_1100000000101000011

private theorem check_11000000001010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010000 :=
  adaptiveCornerCheck_split box_11000000001010000 false check_110000000010100000 check_110000000010100001

private def box_11000000001010001 : RayRectangle := box_1100000000101000.half true true

private def box_110000000010100010 : RayRectangle := box_11000000001010001.half false false

private def box_1100000000101000100 : RayRectangle := box_110000000010100010.half false false

private def pw1222 := cornerPower qLo qHi (17/512:ℚ) (45302702149,45302702154) (by decide +kernel)

private def pw1223 := cornerPower qLo qHi (16728597/16777216:ℚ) (9954108028902,9954108028905) (by decide +kernel)

private def pw1224 := cornerPower qLo qHi (376299/16777216:ℚ) (24327681143,24327681147) (by decide +kernel)

private def pw1225 := cornerPower qLo qHi (605675/16777216:ℚ) (51727667889,51727667894) (by decide +kernel)

private def pw1226 := cornerPower qLo qHi (15843861/16777216:ℚ) (9132708997098,9132708997107) (by decide +kernel)

private def pt277 : CornerPoint qLo qHi := ⟨pw1222,pw903,![pw1223,pw1224,pw1225,pw1226]⟩

private def pw1227 := cornerPower qLo qHi (33518739/33554432:ℚ) (9983145456577,9983145456580) (by decide +kernel)

private def pw1228 := cornerPower qLo qHi (822125/33554432:ℚ) (27984872078,27984872083) (by decide +kernel)

private def pw1229 := cornerPower qLo qHi (1149805/33554432:ℚ) (47624530652,47624530657) (by decide +kernel)

private def pw1230 := cornerPower qLo qHi (31618195/33554432:ℚ) (9100969342000,9100969342009) (by decide +kernel)

private def pt278 : CornerPoint qLo qHi := ⟨pw1222,pw832,![pw1227,pw1228,pw1229,pw1230]⟩

private def gap173Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (17/512:ℚ) pw124.cert.values.hi

private theorem gap173 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((17/512:ℚ):ℝ) (gap173Cap:ℝ) :=
  momentBlendGap_rational_separated pw124 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000100 : Fin 3 → ℚ := ![(4695/32768:ℚ), (9773/32768:ℚ), (-3973753/4194304:ℚ)]

private def mixed_1100000000101000100 : ℚ := (-915/128:ℚ)

private def form_1100000000101000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000100 mixed_1100000000101000100

private theorem check_1100000000101000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000100) (cross:=mixed_1100000000101000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000100) (ps:=profiles) box_1100000000101000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt267 pt196 pt277 pt278 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap173Cap) (gy:=gap126Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap173) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap126) hp (by decide +kernel) hx hy)

private def box_1100000000101000101 : RayRectangle := box_110000000010100010.half false true

private def box_11000000001010001010 : RayRectangle := box_1100000000101000101.half true false

private def pw1231 := cornerPower qLo qHi (4186025/4194304:ℚ) (9968733008036,9968733008039) (by decide +kernel)

private def pw1232 := cornerPower qLo qHi (98391/4194304:ℚ) (26120376500,26120376504) (by decide +kernel)

private def pw1233 := cornerPower qLo qHi (147543/4194304:ℚ) (49644891044,49644891048) (by decide +kernel)

private def pw1234 := cornerPower qLo qHi (3956649/4194304:ℚ) (9116940666720,9116940666729) (by decide +kernel)

private def pt279 : CornerPoint qLo qHi := ⟨pw1222,pw922,![pw1231,pw1232,pw1233,pw1234]⟩

private def pw1235 := cornerPower qLo qHi (16760427/16777216:ℚ) (9984143885389,9984143885392) (by decide +kernel)

private def pw1236 := cornerPower qLo qHi (377237/16777216:ℚ) (24423865819,24423865823) (by decide +kernel)

private def pw1237 := cornerPower qLo qHi (606613/16777216:ℚ) (51854696548,51854696553) (by decide +kernel)

private def pw1238 := cornerPower qLo qHi (15810155/16777216:ℚ) (9101934255623,9101934255631) (by decide +kernel)

private def pt280 : CornerPoint qLo qHi := ⟨pw912,pw922,![pw1235,pw1236,pw1237,pw1238]⟩

private def pw1239 := cornerPower (2-qHi) (2-qLo) (512/17:ℚ) (41092842742437,41092842743932) (by decide +kernel)

private def gap174Cap : ℚ := cornerBlendUpper qHi (17/512:ℚ) (9/256:ℚ) pw1239.cert.values.hi

private theorem gap174 : MomentBlendGap criticalQ ((17/512:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap174Cap:ℝ) :=
  momentBlendGap_rational_separated pw1239 (B:=(17/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010001010 : Fin 3 → ℚ := ![(5251/32768:ℚ), (9701/32768:ℚ), (-15902129/16777216:ℚ)]

private def mixed_11000000001010001010 : ℚ := (-467/64:ℚ)

private def form_11000000001010001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010001010 mixed_11000000001010001010

private theorem check_11000000001010001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010001010) (cross:=mixed_11000000001010001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010001010) (ps:=profiles) box_11000000001010001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt277 pt279 pt269 pt280 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap174Cap) (gy:=gap128Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap174) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap128) hp (by decide +kernel) hx hy)

private def box_11000000001010001011 : RayRectangle := box_1100000000101000101.half true true

private def pw1240 := cornerPower qLo qHi (33551853/33554432:ℚ) (9998781822204,9998781822207) (by decide +kernel)

private def pw1241 := cornerPower qLo qHi (789011/33554432:ℚ) (26219484120,26219484124) (by decide +kernel)

private def pw1242 := cornerPower qLo qHi (1182227/33554432:ℚ) (49770476059,49770476064) (by decide +kernel)

private def pw1243 := cornerPower qLo qHi (31585773/33554432:ℚ) (9086182375787,9086182375796) (by decide +kernel)

private def pt281 : CornerPoint qLo qHi := ⟨pw912,pw832,![pw1240,pw1241,pw1242,pw1243]⟩

private def pw1244 := cornerPower (2-qHi) (2-qLo) (512/11:ℚ) (49230201534901,49230201536920) (by decide +kernel)

private def gap175Cap : ℚ := cornerBlendUpper qHi (11/512:ℚ) (3/128:ℚ) pw1244.cert.values.hi

private theorem gap175 : MomentBlendGap criticalQ ((11/512:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap175Cap:ℝ) :=
  momentBlendGap_rational_separated pw1244 (B:=(11/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010001011 : Fin 3 → ℚ := ![(2587/16384:ℚ), (10049/32768:ℚ), (-15905957/16777216:ℚ)]

private def mixed_11000000001010001011 : ℚ := (-115/16:ℚ)

private def form_11000000001010001011 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010001011 mixed_11000000001010001011

private theorem check_11000000001010001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010001011) (cross:=mixed_11000000001010001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010001011) (ps:=profiles) box_11000000001010001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt279 pt278 pt280 pt281 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap174Cap) (gy:=gap175Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap174) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap175) hp (by decide +kernel) hx hy)

private theorem check_1100000000101000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000101 :=
  adaptiveCornerCheck_split box_1100000000101000101 true check_11000000001010001010 check_11000000001010001011

private theorem check_110000000010100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100010 :=
  adaptiveCornerCheck_split box_110000000010100010 false check_1100000000101000100 check_1100000000101000101

private def box_110000000010100011 : RayRectangle := box_11000000001010001.half false true

private def box_1100000000101000110 : RayRectangle := box_110000000010100011.half false false

private def box_11000000001010001100 : RayRectangle := box_1100000000101000110.half true false

private def box_110000000010100011000 : RayRectangle := box_11000000001010001100.half true false

private def pw1245 := cornerPower qLo qHi (21/1024:ℚ) (21108406672,21108406676) (by decide +kernel)

private def pw1246 := cornerPower qLo qHi (33505177/33554432:ℚ) (9976744114171,9976744114174) (by decide +kernel)

private def pw1247 := cornerPower qLo qHi (737383/33554432:ℚ) (23552781027,23552781031) (by decide +kernel)

private def pw1248 := cornerPower qLo qHi (1228903/33554432:ℚ) (52920712475,52920712480) (by decide +kernel)

private def pw1249 := cornerPower qLo qHi (31637401/33554432:ℚ) (9109732964037,9109732964046) (by decide +kernel)

private def pt282 : CornerPoint qLo qHi := ⟨pw912,pw1245,![pw1246,pw1247,pw1248,pw1249]⟩

private def pw1250 := cornerPower qLo qHi (16768567/16777216:ℚ) (9991830424321,9991830424324) (by decide +kernel)

private def pw1251 := cornerPower qLo qHi (352713/16777216:ℚ) (21955578634,21955578637) (by decide +kernel)

private def pw1252 := cornerPower qLo qHi (631241/16777216:ℚ) (55230856003,55230856008) (by decide +kernel)

private def pw1253 := cornerPower qLo qHi (15801911/16777216:ℚ) (9094413035543,9094413035552) (by decide +kernel)

private def pt283 : CornerPoint qLo qHi := ⟨pw1197,pw1245,![pw1250,pw1251,pw1252,pw1253]⟩

private def gap176Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (21/1024:ℚ) pw921.cert.values.hi

private theorem gap176 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((21/1024:ℚ):ℝ) (gap176Cap:ℝ) :=
  momentBlendGap_rational_separated pw921 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100011000 : Fin 3 → ℚ := ![(5809/32768:ℚ), (609/2048:ℚ), (-15910983/16777216:ℚ)]

private def mixed_110000000010100011000 : ℚ := (-119/16:ℚ)

private def form_110000000010100011000 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100011000 mixed_110000000010100011000

private theorem check_110000000010100011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100011000) (cross:=mixed_110000000010100011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100011000) (ps:=profiles) box_110000000010100011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt269 pt282 pt273 pt283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap168Cap) (gy:=gap176Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap168) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap176) hp (by decide +kernel) hx hy)

private def box_110000000010100011001 : RayRectangle := box_11000000001010001100.half true true

private def box_1100000000101000110010 : RayRectangle := box_110000000010100011001.half false false

private def pw1254 := cornerPower qLo qHi (37/1024:ℚ) (51799835314,51799835319) (by decide +kernel)

private def pw1255 := cornerPower qLo qHi (16760607/16777216:ℚ) (9984313834389,9984313834392) (by decide +kernel)

private def pw1256 := cornerPower qLo qHi (360673/16777216:ℚ) (22746082292,22746082296) (by decide +kernel)

private def pw1257 := cornerPower qLo qHi (622817/16777216:ℚ) (54067206171,54067206175) (by decide +kernel)

private def pw1258 := cornerPower qLo qHi (15810335/16777216:ℚ) (9102098499999,9102098500008) (by decide +kernel)

private def pt284 : CornerPoint qLo qHi := ⟨pw1254,pw1245,![pw1255,pw1256,pw1257,pw1258]⟩

private def pw1259 := cornerPower qLo qHi (2096063/2097152:ℚ) (9991770925527,9991770925530) (by decide +kernel)

private def pw1260 := cornerPower qLo qHi (46145/2097152:ℚ) (23600234610,23600234614) (by decide +kernel)

private def pw1261 := cornerPower qLo qHi (76865/2097152:ℚ) (52984680581,52984680586) (by decide +kernel)

private def pw1262 := cornerPower qLo qHi (1975231/2097152:ℚ) (9094355567806,9094355567815) (by decide +kernel)

private def pt285 : CornerPoint qLo qHi := ⟨pw1254,pw922,![pw1259,pw1260,pw1261,pw1262]⟩

private def gap177Cap : ℚ := cornerBlendUpper qHi (9/256:ℚ) (37/1024:ℚ) pw931.cert.values.hi

private theorem gap177 : MomentBlendGap criticalQ ((9/256:ℚ):ℝ) ((37/1024:ℚ):ℝ) (gap177Cap:ℝ) :=
  momentBlendGap_rational_separated pw931 (B:=(9/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw1263 := cornerPower (2-qHi) (2-qLo) (1024/21:ℚ) (50189951556235,50189951558318) (by decide +kernel)

private def gap178Cap : ℚ := cornerBlendUpper qHi (21/1024:ℚ) (11/512:ℚ) pw1263.cert.values.hi

private theorem gap178 : MomentBlendGap criticalQ ((21/1024:ℚ):ℝ) ((11/512:ℚ):ℝ) (gap178Cap:ℝ) :=
  momentBlendGap_rational_separated pw1263 (B:=(21/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000110010 : Fin 3 → ℚ := ![(701/4096:ℚ), (4919/16384:ℚ), (-1988733/2097152:ℚ)]

private def mixed_1100000000101000110010 : ℚ := (-117/16:ℚ)

private def form_1100000000101000110010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000110010 mixed_1100000000101000110010

private theorem check_1100000000101000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000110010) (cross:=mixed_1100000000101000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000110010) (ps:=profiles) box_1100000000101000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt282 pt280 pt284 pt285 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap177Cap) (gy:=gap178Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap177) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap178) hp (by decide +kernel) hx hy)

private def box_1100000000101000110011 : RayRectangle := box_110000000010100011001.half false true

private def pw1264 := cornerPower qLo qHi (33553047/33554432:ℚ) (9999345795343,9999345795346) (by decide +kernel)

private def pw1265 := cornerPower qLo qHi (722281/33554432:ℚ) (22792829768,22792829772) (by decide +kernel)

private def pw1266 := cornerPower qLo qHi (1246569/33554432:ℚ) (54131544444,54131544449) (by decide +kernel)

private def pw1267 := cornerPower qLo qHi (31586967/33554432:ℚ) (9086726775716,9086726775725) (by decide +kernel)

private def pt286 : CornerPoint qLo qHi := ⟨pw1197,pw922,![pw1264,pw1265,pw1266,pw1267]⟩

private def pw1268 := cornerPower (2-qHi) (2-qLo) (1024/37:ℚ) (39675722509463,39675722510870) (by decide +kernel)

private def gap179Cap : ℚ := cornerBlendUpper qHi (37/1024:ℚ) (19/512:ℚ) pw1268.cert.values.hi

private theorem gap179 : MomentBlendGap criticalQ ((37/1024:ℚ):ℝ) ((19/512:ℚ):ℝ) (gap179Cap:ℝ) :=
  momentBlendGap_rational_separated pw1268 (B:=(37/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000110011 : Fin 3 → ℚ := ![(2963/16384:ℚ), (4993/16384:ℚ), (-15915747/16777216:ℚ)]

private def mixed_1100000000101000110011 : ℚ := (-119/16:ℚ)

private def form_1100000000101000110011 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000110011 mixed_1100000000101000110011

private theorem check_1100000000101000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000110011) (cross:=mixed_1100000000101000110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000110011) (ps:=profiles) box_1100000000101000110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt284 pt285 pt283 pt286 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap179Cap) (gy:=gap178Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap179) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap178) hp (by decide +kernel) hx hy)

private theorem check_110000000010100011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100011001 :=
  adaptiveCornerCheck_split box_110000000010100011001 false check_1100000000101000110010 check_1100000000101000110011

private theorem check_11000000001010001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010001100 :=
  adaptiveCornerCheck_split box_11000000001010001100 true check_110000000010100011000 check_110000000010100011001

private def box_11000000001010001101 : RayRectangle := box_1100000000101000110.half true true

private def box_110000000010100011010 : RayRectangle := box_11000000001010001101.half false false

private def box_1100000000101000110100 : RayRectangle := box_110000000010100011010.half true false

private def pw1269 := cornerPower qLo qHi (23/1024:ℚ) (24382319006,24382319010) (by decide +kernel)

private def pw1270 := cornerPower qLo qHi (8384103/8388608:ℚ) (9991489488556,9991489488559) (by decide +kernel)

private def pw1271 := cornerPower qLo qHi (192921/8388608:ℚ) (25312757468,25312757472) (by decide +kernel)

private def pw1272 := cornerPower qLo qHi (299417/8388608:ℚ) (50804708705,50804708710) (by decide +kernel)

private def pw1273 := cornerPower qLo qHi (7900775/8388608:ℚ) (9094083738103,9094083738112) (by decide +kernel)

private def pt287 : CornerPoint qLo qHi := ⟨pw912,pw1269,![pw1270,pw1271,pw1272,pw1273]⟩

private def pw1274 := cornerPower qLo qHi (33552683/33554432:ℚ) (9999173862589,9999173862592) (by decide +kernel)

private def pw1275 := cornerPower qLo qHi (755413/33554432:ℚ) (24472062014,24472062018) (by decide +kernel)

private def pw1276 := cornerPower qLo qHi (1214165/33554432:ℚ) (51918321763,51918321768) (by decide +kernel)

private def pw1277 := cornerPower qLo qHi (31586603/33554432:ℚ) (9086560809973,9086560809982) (by decide +kernel)

private def pt288 : CornerPoint qLo qHi := ⟨pw1254,pw1269,![pw1274,pw1275,pw1276,pw1277]⟩

private def gap180Cap : ℚ := cornerBlendUpper qHi (11/512:ℚ) (23/1024:ℚ) pw1244.cert.values.hi

private theorem gap180 : MomentBlendGap criticalQ ((11/512:ℚ):ℝ) ((23/1024:ℚ):ℝ) (gap180Cap:ℝ) :=
  momentBlendGap_rational_separated pw1244 (B:=(11/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000110100 : Fin 3 → ℚ := ![(701/4096:ℚ), (2519/8192:ℚ), (-7956241/8388608:ℚ)]

private def mixed_1100000000101000110100 : ℚ := (-117/16:ℚ)

private def form_1100000000101000110100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000110100 mixed_1100000000101000110100

private theorem check_1100000000101000110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000110100) (cross:=mixed_1100000000101000110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000110100) (ps:=profiles) box_1100000000101000110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt280 pt287 pt285 pt288 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap177Cap) (gy:=gap180Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap177) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap180) hp (by decide +kernel) hx hy)

private def box_1100000000101000110101 : RayRectangle := box_110000000010100011010.half true true

private theorem check_1100000000101000110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000110101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000101000110101) (main:=2) ![(4945/1048576:ℚ), (1207/524288:ℚ), (1:ℚ)] ![(2731/524288:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010100011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100011010 :=
  adaptiveCornerCheck_split box_110000000010100011010 true check_1100000000101000110100 check_1100000000101000110101

private def box_110000000010100011011 : RayRectangle := box_11000000001010001101.half false true

private theorem check_110000000010100011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100011011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010100011011) (main:=2) ![(5167/1048576:ℚ), (2249/1048576:ℚ), (1:ℚ)] ![(5697/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001010001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010001101 :=
  adaptiveCornerCheck_split box_11000000001010001101 false check_110000000010100011010 check_110000000010100011011

private theorem check_1100000000101000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000110 :=
  adaptiveCornerCheck_split box_1100000000101000110 true check_11000000001010001100 check_11000000001010001101

private def box_1100000000101000111 : RayRectangle := box_110000000010100011.half false true

private def box_11000000001010001110 : RayRectangle := box_1100000000101000111.half true false

private def box_110000000010100011100 : RayRectangle := box_11000000001010001110.half true false

private def box_1100000000101000111000 : RayRectangle := box_110000000010100011100.half false false

private def pw1278 := cornerPower qLo qHi (39/1024:ℚ) (56307363301,56307363306) (by decide +kernel)

private def pw1279 := cornerPower qLo qHi (16768391/16777216:ℚ) (9991664205794,9991664205797) (by decide +kernel)

private def pw1280 := cornerPower qLo qHi (336505/16777216:ℚ) (20378123517,20378123520) (by decide +kernel)

private def pw1281 := cornerPower qLo qHi (647801/16777216:ℚ) (57544910664,57544910669) (by decide +kernel)

private def pw1282 := cornerPower qLo qHi (15801735/16777216:ℚ) (9094252491089,9094252491098) (by decide +kernel)

private def pt289 : CornerPoint qLo qHi := ⟨pw1278,pw903,![pw1279,pw1280,pw1281,pw1282]⟩

private def pw1283 := cornerPower qLo qHi (33552937/33554432:ℚ) (9999293837528,9999293837531) (by decide +kernel)

private def pw1284 := cornerPower qLo qHi (689623/33554432:ℚ) (21181138115,21181138119) (by decide +kernel)

private def pw1285 := cornerPower qLo qHi (1279447/33554432:ℚ) (56411801501,56411801506) (by decide +kernel)

private def pw1286 := cornerPower qLo qHi (31586857/33554432:ℚ) (9086676621115,9086676621124) (by decide +kernel)

private def pt290 : CornerPoint qLo qHi := ⟨pw1278,pw1245,![pw1283,pw1284,pw1285,pw1286]⟩

private def gap181Cap : ℚ := cornerBlendUpper qHi (19/512:ℚ) (39/1024:ℚ) pw1216.cert.values.hi

private theorem gap181 : MomentBlendGap criticalQ ((19/512:ℚ):ℝ) ((39/1024:ℚ):ℝ) (gap181Cap:ℝ) :=
  momentBlendGap_rational_separated pw1216 (B:=(19/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101000111000 : Fin 3 → ℚ := ![(1561/8192:ℚ), (1237/4096:ℚ), (-994953/1048576:ℚ)]

private def mixed_1100000000101000111000 : ℚ := (-121/16:ℚ)

private def form_1100000000101000111000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101000111000 mixed_1100000000101000111000

private theorem check_1100000000101000111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101000111000) (cross:=mixed_1100000000101000111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101000111000) (ps:=profiles) box_1100000000101000111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt273 pt283 pt289 pt290 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap181Cap) (gy:=gap176Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap181) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap176) hp (by decide +kernel) hx hy)

private def box_1100000000101000111001 : RayRectangle := box_110000000010100011100.half false true

private theorem check_1100000000101000111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000101000111001) (main:=2) ![(5621/1048576:ℚ), (965/524288:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (557/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010100011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100011100 :=
  adaptiveCornerCheck_split box_110000000010100011100 false check_1100000000101000111000 check_1100000000101000111001

private def box_110000000010100011101 : RayRectangle := box_11000000001010001110.half true true

private theorem check_110000000010100011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010100011101) (main:=2) ![(337/65536:ℚ), (2087/1048576:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (1199/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001010001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010001110 :=
  adaptiveCornerCheck_split box_11000000001010001110 true check_110000000010100011100 check_110000000010100011101

private def box_11000000001010001111 : RayRectangle := box_1100000000101000111.half true true

private theorem check_11000000001010001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001010001111) (main:=2) ![(337/65536:ℚ), (2249/1048576:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000111 :=
  adaptiveCornerCheck_split box_1100000000101000111 true check_11000000001010001110 check_11000000001010001111

private theorem check_110000000010100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100011 :=
  adaptiveCornerCheck_split box_110000000010100011 false check_1100000000101000110 check_1100000000101000111

private theorem check_11000000001010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010001 :=
  adaptiveCornerCheck_split box_11000000001010001 false check_110000000010100010 check_110000000010100011

private theorem check_1100000000101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101000 :=
  adaptiveCornerCheck_split box_1100000000101000 true check_11000000001010000 check_11000000001010001

private def box_1100000000101001 : RayRectangle := box_110000000010100.half false true

private def box_11000000001010010 : RayRectangle := box_1100000000101001.half true false

private def box_110000000010100100 : RayRectangle := box_11000000001010010.half false false

private def box_1100000000101001000 : RayRectangle := box_110000000010100100.half true false

private def box_11000000001010010000 : RayRectangle := box_1100000000101001000.half false false

private def pw1287 := cornerPower qLo qHi (21/512:ℚ) (63325220020,63325220025) (by decide +kernel)

private def pw1288 := cornerPower qLo qHi (33515735/33554432:ℚ) (9981727420557,9981727420560) (by decide +kernel)

private def pw1289 := cornerPower qLo qHi (562985/33554432:ℚ) (15356436852,15356436855) (by decide +kernel)

private def pw1290 := cornerPower qLo qHi (1414953/33554432:ℚ) (66170448192,66170448198) (by decide +kernel)

private def pw1291 := cornerPower qLo qHi (31615191/33554432:ℚ) (9099598910196,9099598910205) (by decide +kernel)

private def pt291 : CornerPoint qLo qHi := ⟨pw1287,pw136,![pw1288,pw1289,pw1290,pw1291]⟩

private def pw1292 := cornerPower qLo qHi (16774841/16777216:ℚ) (9997756403636,9997756403639) (by decide +kernel)

private def pw1293 := cornerPower qLo qHi (297287/16777216:ℚ) (16744357094,16744357097) (by decide +kernel)

private def pw1294 := cornerPower qLo qHi (690503/16777216:ℚ) (63671979273,63671979278) (by decide +kernel)

private def pw1295 := cornerPower qLo qHi (15791801/16777216:ℚ) (9085192547128,9085192547137) (by decide +kernel)

private def pt292 : CornerPoint qLo qHi := ⟨pw1287,pw1188,![pw1292,pw1293,pw1294,pw1295]⟩

private def gap182Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (21/512:ℚ) pw966.cert.values.hi

private theorem gap182 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((21/512:ℚ):ℝ) (gap182Cap:ℝ) :=
  momentBlendGap_rational_separated pw966 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000001010010000 : Fin 3 → ℚ := ![(7083/32768:ℚ), (4755/16384:ℚ), (-7963779/8388608:ℚ)]

private def mixed_11000000001010010000 : ℚ := (-509/64:ℚ)

private def form_11000000001010010000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010010000 mixed_11000000001010010000

private theorem check_11000000001010010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010010000) (cross:=mixed_11000000001010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010010000) (ps:=profiles) box_11000000001010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt221 pt271 pt291 pt292 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap182Cap) (gy:=gap167Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap182) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap167) hp (by decide +kernel) hx hy)

private def box_11000000001010010001 : RayRectangle := box_1100000000101001000.half false true

private def box_110000000010100100010 : RayRectangle := box_11000000001010010001.half true false

private def box_1100000000101001000100 : RayRectangle := box_110000000010100100010.half false false

private def pw1296 := cornerPower qLo qHi (17/1024:ℚ) (15100900715,15100900719) (by decide +kernel)

private def pw1297 := cornerPower qLo qHi (16766387/16777216:ℚ) (9989771653164,9989771653167) (by decide +kernel)

private def pw1298 := cornerPower qLo qHi (289357/16777216:ℚ) (16041979828,16041979832) (by decide +kernel)

private def pw1299 := cornerPower qLo qHi (698957/16777216:ℚ) (64911956755,64911956760) (by decide +kernel)

private def pw1300 := cornerPower qLo qHi (15799731/16777216:ℚ) (9092424547318,9092424547327) (by decide +kernel)

private def pt293 : CornerPoint qLo qHi := ⟨pw1287,pw1296,![pw1297,pw1298,pw1299,pw1300]⟩

private def pw1301 := cornerPower qLo qHi (43/1024:ℚ) (65731523907,65731523912) (by decide +kernel)

private def pw1302 := cornerPower qLo qHi (4191303/4194304:ℚ) (9988662059340,9988662059343) (by decide +kernel)

private def pw1303 := cornerPower qLo qHi (68537/4194304:ℚ) (14726255154,14726255157) (by decide +kernel)

private def pw1304 := cornerPower qLo qHi (179129/4194304:ℚ) (67515480058,67515480064) (by decide +kernel)

private def pw1305 := cornerPower qLo qHi (3949639/4194304:ℚ) (9091352836970,9091352836978) (by decide +kernel)

private def pt294 : CornerPoint qLo qHi := ⟨pw1301,pw136,![pw1302,pw1303,pw1304,pw1305]⟩

private def pw1306 := cornerPower qLo qHi (33547593/33554432:ℚ) (9996769752398,9996769752401) (by decide +kernel)

private def pw1307 := cornerPower qLo qHi (563895/33554432:ℚ) (15395797228,15395797232) (by decide +kernel)

private def pw1308 := cornerPower qLo qHi (1415863/33554432:ℚ) (66237910955,66237910960) (by decide +kernel)

private def pw1309 := cornerPower qLo qHi (31581513/33554432:ℚ) (9084240142478,9084240142486) (by decide +kernel)

private def pt295 : CornerPoint qLo qHi := ⟨pw1301,pw1296,![pw1306,pw1307,pw1308,pw1309]⟩

private def pw1310 := cornerPower (2-qHi) (2-qLo) (512/21:ℚ) (37642463667189,37642463668473) (by decide +kernel)

private def gap183Cap : ℚ := cornerBlendUpper qHi (21/512:ℚ) (43/1024:ℚ) pw1310.cert.values.hi

private theorem gap183 : MomentBlendGap criticalQ ((21/512:ℚ):ℝ) ((43/1024:ℚ):ℝ) (gap183Cap:ℝ) :=
  momentBlendGap_rational_separated pw1310 (B:=(21/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap184Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (17/1024:ℚ) pw163.cert.values.hi

private theorem gap184 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((17/1024:ℚ):ℝ) (gap184Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101001000100 : Fin 3 → ℚ := ![(3775/16384:ℚ), (4805/16384:ℚ), (-15936317/16777216:ℚ)]

private def mixed_1100000000101001000100 : ℚ := (-65/8:ℚ)

private def form_1100000000101001000100 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101001000100 mixed_1100000000101001000100

private theorem check_1100000000101001000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101001000100) (cross:=mixed_1100000000101001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101001000100) (ps:=profiles) box_1100000000101001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt291 pt293 pt294 pt295 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap183Cap) (gy:=gap184Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap183) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap184) hp (by decide +kernel) hx hy)

private def box_1100000000101001000101 : RayRectangle := box_110000000010100100010.half false true

private def box_11000000001010010001010 : RayRectangle := box_1100000000101001000101.half true false

private def box_110000000010100100010100 : RayRectangle := box_11000000001010010001010.half false false

private def pw1311 := cornerPower qLo qHi (33/2048:ℚ) (14403029479,14403029483) (by decide +kernel)

private def pw1312 := cornerPower qLo qHi (33539025/33554432:ℚ) (9992723394162,9992723394165) (by decide +kernel)

private def pw1313 := cornerPower qLo qHi (556079/33554432:ℚ) (15058944659,15058944663) (by decide +kernel)

private def pw1314 := cornerPower qLo qHi (1424431/33554432:ℚ) (66874341763,66874341768) (by decide +kernel)

private def pw1315 := cornerPower qLo qHi (31589329/33554432:ℚ) (9087803756429,9087803756438) (by decide +kernel)

private def pt296 : CornerPoint qLo qHi := ⟨pw1301,pw1311,![pw1312,pw1313,pw1314,pw1315]⟩

private def pw1316 := cornerPower qLo qHi (87/2048:ℚ) (66947055885,66947055890) (by decide +kernel)

private def pw1317 := cornerPower qLo qHi (33537721/33554432:ℚ) (9992107614874,9992107614877) (by decide +kernel)

private def pw1318 := cornerPower qLo qHi (540999/33554432:ℚ) (14416838520,14416838524) (by decide +kernel)

private def pw1319 := cornerPower qLo qHi (1442119/33554432:ℚ) (68195295472,68195295477) (by decide +kernel)

private def pw1320 := cornerPower qLo qHi (31588025/33554432:ℚ) (9087209177002,9087209177010) (by decide +kernel)

private def pt297 : CornerPoint qLo qHi := ⟨pw1316,pw136,![pw1317,pw1318,pw1319,pw1320]⟩

private def pw1321 := cornerPower qLo qHi (33546355/33554432:ℚ) (9996185052157,9996185052160) (by decide +kernel)

private def pw1322 := cornerPower qLo qHi (548749/33554432:ℚ) (14745543694,14745543698) (by decide +kernel)

private def pw1323 := cornerPower qLo qHi (1433485/33554432:ℚ) (67549310278,67549310283) (by decide +kernel)

private def pw1324 := cornerPower qLo qHi (31580275/33554432:ℚ) (9083675738155,9083675738164) (by decide +kernel)

private def pt298 : CornerPoint qLo qHi := ⟨pw1316,pw1311,![pw1321,pw1322,pw1323,pw1324]⟩

private def pw1325 := cornerPower (2-qHi) (2-qLo) (1024/43:ℚ) (37276635161691,37276635162954) (by decide +kernel)

private def gap185Cap : ℚ := cornerBlendUpper qHi (43/1024:ℚ) (87/2048:ℚ) pw1325.cert.values.hi

private theorem gap185 : MomentBlendGap criticalQ ((43/1024:ℚ):ℝ) ((87/2048:ℚ):ℝ) (gap185Cap:ℝ) :=
  momentBlendGap_rational_separated pw1325 (B:=(43/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap186Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (33/2048:ℚ) pw163.cert.values.hi

private theorem gap186 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((33/2048:ℚ):ℝ) (gap186Cap:ℝ) :=
  momentBlendGap_rational_separated pw163 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000010100100010100 : Fin 3 → ℚ := ![(1951/8192:ℚ), (2429/8192:ℚ), (-7970625/8388608:ℚ)]

private def mixed_110000000010100100010100 : ℚ := (-33/4:ℚ)

private def form_110000000010100100010100 : CornerBilinear := cornerBilinearOf 2 shift_110000000010100100010100 mixed_110000000010100100010100

private theorem check_110000000010100100010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100100010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010100100010100) (cross:=mixed_110000000010100100010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010100100010100) (ps:=profiles) box_110000000010100100010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt294 pt296 pt297 pt298 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap185Cap) (gy:=gap186Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap185) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap186) hp (by decide +kernel) hx hy)

private def box_110000000010100100010101 : RayRectangle := box_11000000001010010001010.half false true

private theorem check_110000000010100100010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100100010101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010100100010101) (main:=2) ![(3347/524288:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(7185/1048576:ℚ), (1521/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001010010001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010010001010 :=
  adaptiveCornerCheck_split box_11000000001010010001010 false check_110000000010100100010100 check_110000000010100100010101

private def box_11000000001010010001011 : RayRectangle := box_1100000000101001000101.half true true

private theorem check_11000000001010010001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010010001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001010010001011) (main:=2) ![(6571/1048576:ℚ), (1419/1048576:ℚ), (1:ℚ)] ![(7185/1048576:ℚ), (1595/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101001000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101001000101 :=
  adaptiveCornerCheck_split box_1100000000101001000101 true check_11000000001010010001010 check_11000000001010010001011

private theorem check_110000000010100100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100100010 :=
  adaptiveCornerCheck_split box_110000000010100100010 false check_1100000000101001000100 check_1100000000101001000101

private def box_110000000010100100011 : RayRectangle := box_11000000001010010001.half true true

private theorem check_110000000010100100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100100011 :=
  adaptiveCornerCheck_omitted (r:=box_110000000010100100011) (main:=2) ![⟨(65731523907,65731523912),
    (1543929173848,1543929173904),
    (1586520166651,1586520166707)⟩,⟨(15810883800,15810883804),
    (909607196120,909607196163),
    (940534548644,940534548688)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9079888910832,9079888910841),
    (9641241459759,9641241459768),
    (9658817718525,9658817718534)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000001010010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010010001 :=
  adaptiveCornerCheck_split box_11000000001010010001 true check_110000000010100100010 check_110000000010100100011

private theorem check_1100000000101001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101001000 :=
  adaptiveCornerCheck_split box_1100000000101001000 false check_11000000001010010000 check_11000000001010010001

private def box_1100000000101001001 : RayRectangle := box_110000000010100100.half true true

private def box_11000000001010010010 : RayRectangle := box_1100000000101001001.half false false

private def box_110000000010100100100 : RayRectangle := box_11000000001010010010.half true false

private def box_1100000000101001001000 : RayRectangle := box_110000000010100100100.half false false

private def pw1326 := cornerPower qLo qHi (41/1024:ℚ) (60952200261,60952200266) (by decide +kernel)

private def pw1327 := cornerPower qLo qHi (33534611/33554432:ℚ) (9990639056695,9990639056698) (by decide +kernel)

private def pw1328 := cornerPower qLo qHi (609645/33554432:ℚ) (17422030374,17422030378) (by decide +kernel)

private def pw1329 := cornerPower qLo qHi (1363309/33554432:ℚ) (62383617845,62383617850) (by decide +kernel)

private def pw1330 := cornerPower qLo qHi (31601299/33554432:ℚ) (9093262338045,9093262338054) (by decide +kernel)

private def pt299 : CornerPoint qLo qHi := ⟨pw1326,pw1188,![pw1327,pw1328,pw1329,pw1330]⟩

private def pw1331 := cornerPower qLo qHi (33551263/33554432:ℚ) (9998503146343,9998503146346) (by decide +kernel)

private def pw1332 := cornerPower qLo qHi (625761/33554432:ℚ) (18157612000,18157612004) (by decide +kernel)

private def pw1333 := cornerPower qLo qHi (1346657/33554432:ℚ) (61180232497,61180232502) (by decide +kernel)

private def pw1334 := cornerPower qLo qHi (31585183/33554432:ℚ) (9085913371891,9085913371900) (by decide +kernel)

private def pt300 : CornerPoint qLo qHi := ⟨pw1326,pw1207,![pw1331,pw1332,pw1333,pw1334]⟩

private def gap187Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (41/1024:ℚ) pw966.cert.values.hi

private theorem gap187 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((41/1024:ℚ):ℝ) (gap187Cap:ℝ) :=
  momentBlendGap_rational_separated pw966 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000101001001000 : Fin 3 → ℚ := ![(3439/16384:ℚ), (4857/16384:ℚ), (-7963457/8388608:ℚ)]

private def mixed_1100000000101001001000 : ℚ := (-125/16:ℚ)

private def form_1100000000101001001000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000101001001000 mixed_1100000000101001001000

private theorem check_1100000000101001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101001001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101001001000) (cross:=mixed_1100000000101001001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101001001000) (ps:=profiles) box_1100000000101001001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt271 pt275 pt299 pt300 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap187Cap) (gy:=gap171Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap187) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap171) hp (by decide +kernel) hx hy)

private def box_1100000000101001001001 : RayRectangle := box_110000000010100100100.half false true

private theorem check_1100000000101001001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101001001001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101001001001) (main:=2) ![⟨(62134528979,62134528984),
    (1522318367535,1522318367590),
    (1543929173848,1543929173904)⟩,⟨(17266611770,17266611774),
    (940534548644,940534548688),
    (970756514486,970756514530)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9087358276476,9087358276484),
    (9647102737018,9647102737027),
    (9658817718525,9658817718534)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010100100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100100100 :=
  adaptiveCornerCheck_split box_110000000010100100100 false check_1100000000101001001000 check_1100000000101001001001

private def box_110000000010100100101 : RayRectangle := box_11000000001010010010.half true true

private theorem check_110000000010100100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100100101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010100100101) (main:=2) ![(5853/1048576:ℚ), (889/524288:ℚ), (1:ℚ)] ![(6675/1048576:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001010010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010010010 :=
  adaptiveCornerCheck_split box_11000000001010010010 true check_110000000010100100100 check_110000000010100100101

private def box_11000000001010010011 : RayRectangle := box_1100000000101001001.half false true

private theorem check_11000000001010010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010010011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001010010011) (main:=2) ![(791/131072:ℚ), (1631/1048576:ℚ), (1:ℚ)] ![(7185/1048576:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101001001 :=
  adaptiveCornerCheck_split box_1100000000101001001 false check_11000000001010010010 check_11000000001010010011

private theorem check_110000000010100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100100 :=
  adaptiveCornerCheck_split box_110000000010100100 true check_1100000000101001000 check_1100000000101001001

private def box_110000000010100101 : RayRectangle := box_11000000001010010.half false true

private theorem check_110000000010100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010100101) (main:=2) ![(6817/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (1031/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010010 :=
  adaptiveCornerCheck_split box_11000000001010010 false check_110000000010100100 check_110000000010100101

private def box_11000000001010011 : RayRectangle := box_1100000000101001.half true true

private theorem check_11000000001010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001010011) (main:=2) ![(5853/1048576:ℚ), (965/524288:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101001 :=
  adaptiveCornerCheck_split box_1100000000101001 true check_11000000001010010 check_11000000001010011

private theorem check_110000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010100 :=
  adaptiveCornerCheck_split box_110000000010100 false check_1100000000101000 check_1100000000101001

private def box_110000000010101 : RayRectangle := box_11000000001010.half true true

private def box_1100000000101010 : RayRectangle := box_110000000010101.half false false

private def box_11000000001010100 : RayRectangle := box_1100000000101010.half false false

private def box_110000000010101000 : RayRectangle := box_11000000001010100.half true false

private def box_1100000000101010000 : RayRectangle := box_110000000010101000.half false false

private def box_11000000001010100000 : RayRectangle := box_1100000000101010000.half true false

private def pw1335 := cornerPower qLo qHi (33514809/33554432:ℚ) (9981290317919,9981290317922) (by decide +kernel)

private def pw1336 := cornerPower qLo qHi (891591/33554432:ℚ) (31824244427,31824244431) (by decide +kernel)

private def pw1337 := cornerPower qLo qHi (1088199/33554432:ℚ) (43644040580,43644040585) (by decide +kernel)

private def pw1338 := cornerPower qLo qHi (31614265/33554432:ℚ) (9099176482195,9099176482204) (by decide +kernel)

private def pt301 : CornerPoint qLo qHi := ⟨pw122,pw932,![pw1335,pw1336,pw1337,pw1338]⟩

private def pw1339 := cornerPower qLo qHi (33548821/33554432:ℚ) (9997349742166,9997349742169) (by decide +kernel)

private def pw1340 := cornerPower qLo qHi (857579/33554432:ℚ) (29921657448,29921657452) (by decide +kernel)

private def pw1341 := cornerPower qLo qHi (1119723/33554432:ℚ) (45664856182,45664856187) (by decide +kernel)

private def pw1342 := cornerPower qLo qHi (31582741/33554432:ℚ) (9084800000585,9084800000593) (by decide +kernel)

private def pt302 : CornerPoint qLo qHi := ⟨pw1222,pw932,![pw1339,pw1340,pw1341,pw1342]⟩

private def shift_11000000001010100000 : Fin 3 → ℚ := ![(4593/32768:ℚ), (10319/32768:ℚ), (-3975391/4194304:ℚ)]

private def mixed_11000000001010100000 : ℚ := (-449/64:ℚ)

private def form_11000000001010100000 : CornerBilinear := cornerBilinearOf 2 shift_11000000001010100000 mixed_11000000001010100000

private theorem check_11000000001010100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001010100000) (cross:=mixed_11000000001010100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001010100000) (ps:=profiles) box_11000000001010100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt196 pt301 pt278 pt302 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw124,pw123,pw71] (by decide +kernel) (gx:=gap173Cap) (gy:=gap130Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap173) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap130) hp (by decide +kernel) hx hy)

private def box_11000000001010100001 : RayRectangle := box_1100000000101010000.half true true

private theorem check_11000000001010100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001010100001) (main:=2) ![(1/256:ℚ), (1469/524288:ℚ), (1:ℚ)] ![(4777/1048576:ℚ), (3513/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101010000 :=
  adaptiveCornerCheck_split box_1100000000101010000 true check_11000000001010100000 check_11000000001010100001

private def box_1100000000101010001 : RayRectangle := box_110000000010101000.half false true

private theorem check_1100000000101010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101010001 :=
  adaptiveCornerCheck_omitted (r:=box_1100000000101010001) (main:=2) ![⟨(47432651404,47432651408),
    (1364410794181,1364410794234),
    (1410801822968,1410801823021)⟩,⟨(29611959643,29611959648),
    (1112907909340,1112907909388),
    (1217925126736,1217925126785)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9072421812254,9072421812263),
    (9629511313651,9629511313660),
    (9664671430177,9664671430186)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000000010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010101000 :=
  adaptiveCornerCheck_split box_110000000010101000 false check_1100000000101010000 check_1100000000101010001

private def box_110000000010101001 : RayRectangle := box_11000000001010100.half true true

private theorem check_110000000010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010101001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000010101001) (main:=2) ![(1/256:ℚ), (827/262144:ℚ), (1:ℚ)] ![(2615/524288:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010100 :=
  adaptiveCornerCheck_split box_11000000001010100 true check_110000000010101000 check_110000000010101001

private def box_11000000001010101 : RayRectangle := box_1100000000101010.half false true

private theorem check_11000000001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001010101) (main:=2) ![(4945/1048576:ℚ), (323/131072:ℚ), (1:ℚ)] ![(6179/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101010 :=
  adaptiveCornerCheck_split box_1100000000101010 false check_11000000001010100 check_11000000001010101

private def box_1100000000101011 : RayRectangle := box_110000000010101.half false true

private theorem check_1100000000101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000101011) (main:=2) ![(5853/1048576:ℚ), (323/131072:ℚ), (1:ℚ)] ![(8247/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010101 :=
  adaptiveCornerCheck_split box_110000000010101 false check_1100000000101010 check_1100000000101011

private theorem check_11000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001010 :=
  adaptiveCornerCheck_split box_11000000001010 true check_110000000010100 check_110000000010101

private def box_11000000001011 : RayRectangle := box_1100000000101.half false true

private theorem check_11000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000001011) (main:=2) ![(1959/262144:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_split box_1100000000101 false check_11000000001010 check_11000000001011

private theorem check_110000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000011) (main:=2) ![(1/256:ℚ), (1/256:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000001) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def box_11000000100 : RayRectangle := box_1100000010.half true false

private theorem check_11000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_omitted (r:=box_11000000100) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8322777298077,8322777298090),
    (9053944576526,9053944576545),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_11000000101 : RayRectangle := box_1100000010.half true true

private theorem check_11000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000101) (main:=2) ![(97/8192:ℚ), (1/256:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 true check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half true true

private theorem check_1100000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000011) (main:=2) ![(97/8192:ℚ), (97/8192:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)], ![(1004265883/2097152000:ℚ), (65168559/167772160:ℚ), (556558259/4194304000:ℚ)], ![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)], ![(4020147477/8388608000:ℚ), (3302310163/8388608000:ℚ), (26653759/209715200:ℚ)], ![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)], ![(162332131/335544320:ℚ), (1608666071/4194304000:ℚ), (1112972583/8388608000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(16253955/33554432:ℚ), (1652401109/4194304000:ℚ), (127539629/1048576000:ℚ)]]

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


end HlawkaLowerHigh2QuadraticMixedChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (815/2112:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(247/2000:ℚ), (489/1280:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(755/6336:ℚ), (689/1760:ℚ), (15503/31680:ℚ), (0:ℚ)], ![(151/1280:ℚ), (6201/16000:ℚ), (15503/32000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (251/660:ℚ), (49/99:ℚ), (0:ℚ)], ![(247/2000:ℚ), (753/2000:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (689/1760:ℚ), (49/99:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (6201/16000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(15503/31680:ℚ), (815/2112:ℚ), (247/1980:ℚ)], ![(1004265883/2097152000:ℚ), (65168559/167772160:ℚ), (556558259/4194304000:ℚ)], ![(15503/31680:ℚ), (689/1760:ℚ), (755/6336:ℚ)], ![(4020147477/8388608000:ℚ), (3302310163/8388608000:ℚ), (26653759/209715200:ℚ)], ![(49/99:ℚ), (251/660:ℚ), (247/1980:ℚ)], ![(162332131/335544320:ℚ), (1608666071/4194304000:ℚ), (1112972583/8388608000:ℚ)], ![(49/99:ℚ), (689/1760:ℚ), (1799/15840:ℚ)], ![(16253955/33554432:ℚ), (1652401109/4194304000:ℚ), (127539629/1048576000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh2QuadraticMixedChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

