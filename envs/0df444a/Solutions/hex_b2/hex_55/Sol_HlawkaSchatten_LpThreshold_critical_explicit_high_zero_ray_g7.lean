-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:16:12.883124+00:00
-- url     : https://prove2.me/submissions/d71e736f-1037-4297-97af-8c738f412fbe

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

namespace HlawkaLowerHigh7QuadraticMixedChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3972640069/8388608000:ℚ), (697009273/1677721600:ℚ), (465460783/4194304000:ℚ)]⟩,
  ⟨![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)]⟩,
  ⟨![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(496492903/1048576000:ℚ), (1789220273/4194304000:ℚ), (83822423/838860800:ℚ)]⟩,
  ⟨![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)]⟩,
  ⟨![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(812941409/1677721600:ℚ), (8714179/20971520:ℚ), (167645871/1677721600:ℚ)]⟩,
  ⟨![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)]⟩,
  ⟨![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(25398609/52428800:ℚ), (894816149/2097152000:ℚ), (186391491/2097152000:ℚ)]⟩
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

private def pw8 := cornerPower qLo qHi (487167/2097152:ℚ) (989030713718,989030713736) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (561409/2097152:ℚ) (1238356988598,1238356988618) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (3632895/2097152:ℚ) (23889574071262,23889574071405) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (10806961/16777216:ℚ) (4980194551991,4980194552017) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (5970255/16777216:ℚ) (1944395056626,1944395056650) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (2418353/16777216:ℚ) (464225747407,464225747419) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (19195569/16777216:ℚ) (12379136200965,12379136200985) (by decide +kernel)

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

private def shift_000 : Fin 3 → ℚ := ![(-594549/4194304:ℚ), (1200937/16777216:ℚ), (-3603603/4194304:ℚ)]

private def mixed_000 : ℚ := (-1757029/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw18,pw19] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw20 := cornerPower qLo qHi (1025711/2097152:ℚ) (3218865924909,3218865924937) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (22865/2097152:ℚ) (7754906145,7754906149) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (3122863/2097152:ℚ) (18796479149606,18796479149688) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw20,pw21,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (11789175/16777216:ℚ) (5716443602001,5716443602026) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (3400567/16777216:ℚ) (796808256925,796808256941) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (4988041/16777216:ℚ) (1462371761728,1462371761750) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (20177783/16777216:ℚ) (13398012324959,13398012324989) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw26,pw27,pw28,pw29]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(2202275/8388608:ℚ), (752545/8388608:ℚ), (-14437197/16777216:ℚ)]

private def mixed_0010 : ℚ := (980641/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw16,pw31,pw32] (by decide +kernel) (gx:=gap2Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw33 := cornerPower qLo qHi (19667579/33554432:ℚ) (4288350786279,4288350786307) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (2890363/33554432:ℚ) (205274918185,205274918193) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (5498245/33554432:ℚ) (568815022783,568815022797) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (44833403/33554432:ℚ) (15829616886199,15829616886250) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (26828853/33554432:ℚ) (7014947137116,7014947137135) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (6725579/33554432:ℚ) (782824009713,782824009729) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (1663029/33554432:ℚ) (85479420938,85479420944) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (35217461/33554432:ℚ) (10796851574601,10796851574610) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-1020627/4194304:ℚ), (-365697/4194304:ℚ), (-1908321/2097152:ℚ)]

private def mixed_00110 : ℚ := (-244841/262144:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt3 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw18,pw44,pw45] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw46 := cornerPower qLo qHi (12334311/16777216:ℚ) (6141028077218,6141028077241) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (248601/16777216:ℚ) (12611292835,12611292839) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (20722919/16777216:ℚ) (13976236735307,13976236735342) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw46,pw47,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (27757493/33554432:ℚ) (7403672326141,7403672326159) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (2591669/33554432:ℚ) (172683836497,172683836504) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (5796939/33554432:ℚ) (618564518243,618564518257) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (36146101/33554432:ℚ) (11251556898361,11251556898373) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := 4*(pw41.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(1927333/4194304:ℚ), (15161/4194304:ℚ), (-3789855/4194304:ℚ)]

private def mixed_001110 : ℚ := (205475/262144:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw55,pw56] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw57 := cornerPower qLo qHi (3249867/4194304:ℚ) (6674137701233,6674137701254) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (104139/4194304:ℚ) (28579951210,28579951214) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (420149/4194304:ℚ) (260744890788,260744890798) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (4822731/4194304:ℚ) (12476743414847,12476743414869) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (29718587/33554432:ℚ) (8249697555969,8249697555983) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (3835845/33554432:ℚ) (321470781364,321470781374) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (358459/33554432:ℚ) (7508391932,7508391935) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (33912891/33554432:ℚ) (10169848398700,10169848398704) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw41,pw3,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw66.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-396291/1048576:ℚ), (-1084767/4194304:ℚ), (-15831105/16777216:ℚ)]

private def mixed_0011110 : ℚ := (-389855/131072:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt8 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw54,pw66,pw68] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw69 := cornerPower qLo qHi (28800173/33554432:ℚ) (7849285721016,7849285721031) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (559955/33554432:ℚ) (15225648049,15225648053) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (37188781/33554432:ℚ) (11770303913992,11770303914008) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw69,pw70,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (7524673/8388608:ℚ) (8417559096464,8417559096477) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (184641/8388608:ℚ) (23612597570,23612597574) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (863935/8388608:ℚ) (272465187824,272465187834) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (8573249/8388608:ℚ) (10351103996215,10351103996221) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw41,![pw72,pw73,pw74,pw75]⟩

private def gap6Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(1258671/2097152:ℚ), (-244047/2097152:ℚ), (-15662675/16777216:ℚ)]

private def mixed_00111110 : ℚ := (230019/131072:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt10 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw76,pw44,pw77] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw78 := cornerPower qLo qHi (29428057/33554432:ℚ) (8122237355920,8122237355934) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (67929/33554432:ℚ) (537768003,537768006) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (2029223/33554432:ℚ) (117179005240,117179005246) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (35719513/33554432:ℚ) (11041820100555,11041820100565) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw65,pw41,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (31451559/33554432:ℚ) (9025064767270,9025064767279) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (2102873/33554432:ℚ) (123991012725,123991012732) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (5721/33554432:ℚ) (10651744,10651747) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (33548711/33554432:ℚ) (9997297788179,9997297788182) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw65,pw3,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw87.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_001111110 : Fin 3 → ℚ := ![(-171099/262144:ℚ), (-515719/1048576:ℚ), (-16407315/16777216:ℚ)]

private def mixed_001111110 : ℚ := (-17267/2048:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 2 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw66,pw87,pw89] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def pw90 := cornerPower qLo qHi (2058339/2097152:ℚ) (9708255322665,9708255322670) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (38813/2097152:ℚ) (17939504729,17939504733) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw90,pw91,pw91,pw90]⟩

private def gap8Cap : ℚ := 4*(pw86.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_001111111 : Fin 3 → ℚ := ![(-433289/1048576:ℚ), (-184395/524288:ℚ), (-1009763/1048576:ℚ)]

private def mixed_001111111 : ℚ := (-405615/65536:ℚ)

private def form_001111111 : CornerBilinear := cornerBilinearOf 2 shift_001111111 mixed_001111111

private theorem check_001111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111) (cross:=mixed_001111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111) (ps:=profiles) box_001111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt14 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw76,pw66,pw93] (by decide +kernel) (gx:=gap8Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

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

private def pw94 := cornerPower qLo qHi (9148155/16777216:ℚ) (3824216421320,3824216421348) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (16017669/16777216:ℚ) (9292009251035,9292009251043) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (17536763/16777216:ℚ) (10726995409549,10726995409557) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw94,pw95,pw94,pw96]⟩

private def pw97 := cornerPower qLo qHi (28088357/33554432:ℚ) (7544032674253,7544032674270) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (22243291/33554432:ℚ) (5211990331747,5211990331772) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (11311141/33554432:ℚ) (1784480473979,1784480474003) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw97,pw98,pw99,pw97]⟩

private def gap9Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(-594549/4194304:ℚ), (212479/1048576:ℚ), (-3603603/4194304:ℚ)]

private def mixed_0100 : ℚ := (-214341/4194304:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 2 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt18 pt3 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw100,pw101,pw102] (by decide +kernel) (gx:=gap0Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def pw103 := cornerPower qLo qHi (25072671/33554432:ℚ) (6301212435595,6301212435617) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (42036193/33554432:ℚ) (14293079348239,14293079348276) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw103,pw104,pw103,pw103]⟩

private def pw105 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (11470795/16777216:ℚ) (5473698645488,5473698645514) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (13695029/16777216:ℚ) (7248940856505,7248940856524) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (7276491/16777216:ℚ) (2660596001644,2660596001671) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (15665099/16777216:ℚ) (8969931261425,8969931261434) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw105,pw7,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (3704917/4194304:ℚ) (8214856234278,8214856234292) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (4683691/4194304:ℚ) (11911449311955,11911449311972) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (2656341/4194304:ℚ) (4848209225857,4848209225884) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw105,pw0,![pw110,pw111,pw112,pw112]⟩

private def pw113 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw113.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_01010 : Fin 3 → ℚ := ![(-529591/4194304:ℚ), (1926707/8388608:ℚ), (-13638313/16777216:ℚ)]

private def mixed_01010 : ℚ := (78615/2097152:ℚ)

private def form_01010 : CornerBilinear := cornerBilinearOf 2 shift_01010 mixed_01010

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010) (cross:=mixed_01010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010) (ps:=profiles) box_01010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw114,pw113,pw115] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw116 := cornerPower qLo qHi (26511523/33554432:ℚ) (6883894755508,6883894755529) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (32208733/33554432:ℚ) (9371849586791,9371849586798) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (18122915/33554432:ℚ) (3766933197549,3766933197577) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw105,pw105,![pw116,pw117,pw118,pw116]⟩

private def pw119 := cornerPower qLo qHi (15593467/16777216:ℚ) (8905007982934,8905007982944) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (13766661/16777216:ℚ) (7309127632059,7309127632077) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (7204859/16777216:ℚ) (2619202798447,2619202798474) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (11399163/16777216:ℚ) (5419620872740,5419620872766) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw7,pw105,![pw119,pw120,pw121,pw122]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010110 : Fin 3 → ℚ := ![(-1895175/4194304:ℚ), (2038439/4194304:ℚ), (-17292945/16777216:ℚ)]

private def mixed_010110 : ℚ := (117839/262144:ℚ)

private def form_010110 : CornerBilinear := cornerBilinearOf 2 shift_010110 mixed_010110

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110) (cross:=mixed_010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110) (ps:=profiles) box_010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt19 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw100,pw101,pw88] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half false false

private def pw123 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (28835977/33554432:ℚ) (7864757613508,7864757613524) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (29884279/33554432:ℚ) (8322716824943,8322716824956) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (16253065/33554432:ℚ) (3169791040963,3169791040991) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (24641673/33554432:ℚ) (6130398425612,6130398425635) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw123,pw105,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (31955735/33554432:ℚ) (9255440267129,9255440267137) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (35153129/33554432:ℚ) (10765608556602,10765608556610) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (19372823/33554432:ℚ) (4186934151630,4186934151657) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw123,pw0,![pw128,pw129,pw130,pw130]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw131.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw113.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101110 : Fin 3 → ℚ := ![(-251467/2097152:ℚ), (1114821/4194304:ℚ), (-7221291/8388608:ℚ)]

private def mixed_0101110 : ℚ := (8055/524288:ℚ)

private def form_0101110 : CornerBilinear := cornerBilinearOf 2 shift_0101110 mixed_0101110

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101110) (cross:=mixed_0101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101110) (ps:=profiles) box_0101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt22 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw89,pw17,pw43] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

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

private def pw132 := cornerPower qLo qHi (24634929/33554432:ℚ) (6127739413612,6127739413635) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (17308111/33554432:ℚ) (3502054759336,3502054759364) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (7857713/33554432:ℚ) (1001738765816,1001738765835) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (33023537/33554432:ℚ) (9750391781643,9750391781648) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (7483847/8388608:ℚ) (8345288087051,8345288087064) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (3001913/8388608:ℚ) (1961752590131,1961752590155) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1192391/8388608:ℚ) (454053369394,454053369406) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw136,pw137,pw138,pw136]⟩

private def gap16Cap : ℚ := 4*(pw41.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw41 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011000 : Fin 3 → ℚ := ![(-1020627/4194304:ℚ), (1002241/4194304:ℚ), (-1908321/2097152:ℚ)]

private def mixed_011000 : ℚ := (-10691/131072:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt27 pt8 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw31,pw42,pw77] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private def pw139 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (6777743/8388608:ℚ) (7132222113824,7132222113843) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (3708017/8388608:ℚ) (2741917757110,2741917757137) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1534863/8388608:ℚ) (677484730273,677484730288) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (7826319/8388608:ℚ) (8958624797700,8958624797709) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw139,pw15,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (7622553/8388608:ℚ) (8591762930872,8591762930884) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (4960359/8388608:ℚ) (4348588795876,4348588795903) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (2379673/8388608:ℚ) (1357537766186,1357537766208) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (6573977/8388608:ℚ) (6795370548451,6795370548472) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw139,pw7,![pw144,pw145,pw146,pw147]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw18.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw42.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw148 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw149 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_0110010 : Fin 3 → ℚ := ![(-453079/2097152:ℚ), (259407/1048576:ℚ), (-14605209/16777216:ℚ)]

private def mixed_0110010 : ℚ := (18547/131072:ℚ)

private def form_0110010 : CornerBilinear := cornerBilinearOf 2 shift_0110010 mixed_0110010

private theorem check_0110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110010) (cross:=mixed_0110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110010) (ps:=profiles) box_0110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt19 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw148,pw149,pw92] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_0110011 : RayRectangle := box_011001.half false true

private def box_01100110 : RayRectangle := box_0110011.half true false

private def pw150 := cornerPower qLo qHi (28961689/33554432:ℚ) (7919170213365,7919170213381) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (17175655/33554432:ℚ) (3459671955982,3459671956009) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (7990169/33554432:ℚ) (1028634285968,1028634285986) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw139,pw139,![pw150,pw151,pw152,pw150]⟩

private def pw153 := cornerPower qLo qHi (31424829/33554432:ℚ) (9012910798397,9012910798406) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (14712515/33554432:ℚ) (2706971073466,2706971073493) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (6259005/33554432:ℚ) (698513278091,698513278107) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (27230525/33554432:ℚ) (7182135689312,7182135689331) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw15,pw139,![pw153,pw154,pw155,pw156]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw42.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100110 : Fin 3 → ℚ := ![(-181227/262144:ℚ), (1330263/2097152:ℚ), (-8636613/8388608:ℚ)]

private def mixed_01100110 : ℚ := (90319/65536:ℚ)

private def form_01100110 : CornerBilinear := cornerBilinearOf 2 shift_01100110 mixed_01100110

private theorem check_01100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100110) (cross:=mixed_01100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100110) (ps:=profiles) box_01100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt28 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw31,pw42,pw88] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_01100111 : RayRectangle := box_0110011.half true true

private def pw157 := cornerPower qLo qHi (32931257/33554432:ℚ) (9707242872049,9707242872054) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (17400391/33554432:ℚ) (3531694612597,3531694612625) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (7765433/33554432:ℚ) (983156950321,983156950340) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (24542649/33554432:ℚ) (6091398216670,6091398216694) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw157,pw158,pw159,pw160]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw18.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw162 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_01100111 : Fin 3 → ℚ := ![(-432273/2097152:ℚ), (317457/1048576:ℚ), (-15187179/16777216:ℚ)]

private def mixed_01100111 : ℚ := (22095/262144:ℚ)

private def form_01100111 : CornerBilinear := cornerBilinearOf 2 shift_01100111 mixed_01100111

private theorem check_01100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100111) (cross:=mixed_01100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100111) (ps:=profiles) box_01100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt30 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw161,pw55,pw162] (by decide +kernel) (gx:=gap19Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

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

private def pw163 := cornerPower qLo qHi (28205461/33554432:ℚ) (7593943745790,7593943745808) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (9543275/33554432:ℚ) (1363098810140,1363098810161) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (3039637/33554432:ℚ) (222329945100,222329945109) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (32399765/33554432:ℚ) (9460102468522,9460102468528) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw41,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (31114417/33554432:ℚ) (8872211679302,8872211679312) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (6634319/33554432:ℚ) (766055146012,766055146028) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (1754289/33554432:ℚ) (93032521062,93032521068) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw167,pw168,pw169,pw167]⟩

private def gap22Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101000 : Fin 3 → ℚ := ![(-396291/1048576:ℚ), (170525/524288:ℚ), (-15831105/16777216:ℚ)]

private def mixed_01101000 : ℚ := (-9611/131072:ℚ)

private def form_01101000 : CornerBilinear := cornerBilinearOf 2 shift_01101000 mixed_01101000

private theorem check_01101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101000) (cross:=mixed_01101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101000) (ps:=profiles) box_01101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt34 pt12 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw55,pw76,pw115] (by decide +kernel) (gx:=gap5Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw170 := cornerPower qLo qHi (16250859/16777216:ℚ) (9507327508014,9507327508020) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (4720661/16777216:ℚ) (1340090340090,1340090340112) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (1570795/16777216:ℚ) (234264758356,234264758365) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (14153707/16777216:ℚ) (7637496121196,7637496121213) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw170,pw171,pw172,pw173]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw66.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw174 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_01101001 : Fin 3 → ℚ := ![(-577215/1048576:ℚ), (1052477/2097152:ℚ), (-8100741/8388608:ℚ)]

private def mixed_01101001 : ℚ := (171313/131072:ℚ)

private def form_01101001 : CornerBilinear := cornerBilinearOf 2 shift_01101001 mixed_01101001

private theorem check_01101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101001) (cross:=mixed_01101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101001) (ps:=profiles) box_01101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt28 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw18,pw174,pw100] (by decide +kernel) (gx:=gap5Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def box_0110101000 : RayRectangle := box_011010100.half true false

private def pw175 := cornerPower qLo qHi (30277961/33554432:ℚ) (8497160002943,8497160002955) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (5373623/33554432:ℚ) (548516573741,548516573754) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (917833/33554432:ℚ) (33321569334,33321569338) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (32375113/33554432:ℚ) (9448696597348,9448696597355) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw41,pw65,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (31912497/33554432:ℚ) (9235599387417,9235599387425) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (3739087/33554432:ℚ) (308713475435,308713475446) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (455217/33554432:ℚ) (10965608376,10965608379) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw179,pw180,pw181,pw179]⟩

private def gap24Cap : ℚ := 4*(pw86.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw182 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw183 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0110101000 : Fin 3 → ℚ := ![(-171099/262144:ℚ), (343037/524288:ℚ), (-16407315/16777216:ℚ)]

private def mixed_0110101000 : ℚ := (24609/16384:ℚ)

private def form_0110101000 : CornerBilinear := cornerBilinearOf 2 shift_0110101000 mixed_0110101000

private theorem check_0110101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101000) (cross:=mixed_0110101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101000) (ps:=profiles) box_0110101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt37 pt16 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw44,pw182,pw183] (by decide +kernel) (gx:=gap7Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_0110101001 : RayRectangle := box_011010100.half true true

private def pw184 := cornerPower qLo qHi (32500803/33554432:ℚ) (9506903290450,9506903290456) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (5247933/33554432:ℚ) (528321231533,528321231547) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (1043523/33554432:ℚ) (40838393849,40838393854) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (30403651/33554432:ℚ) (8553134933724,8553134933736) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw65,pw41,![pw184,pw185,pw186,pw187]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw87.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101001 : Fin 3 → ℚ := ![(-417055/524288:ℚ), (177105/262144:ℚ), (-16429661/16777216:ℚ)]

private def mixed_0110101001 : ℚ := (124075/32768:ℚ)

private def form_0110101001 : CornerBilinear := cornerBilinearOf 2 shift_0110101001 mixed_0110101001

private theorem check_0110101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101001) (cross:=mixed_0110101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101001) (ps:=profiles) box_0110101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt35 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw54,pw87,pw100] (by decide +kernel) (gx:=gap7Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_split box_011010100 true check_0110101000 check_0110101001

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw188 := cornerPower qLo qHi (32289651/33554432:ℚ) (9409194778401,9409194778408) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1264781/33554432:ℚ) (55390350511,55390350516) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (216205/33554432:ℚ) (3369230826,3369230829) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (33338227/33554432:ℚ) (9898066985711,9898066985715) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw86,pw3,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (16346731/16777216:ℚ) (9596378964901,9596378964907) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1479061/16777216:ℚ) (212954323886,212954323894) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (93803/16777216:ℚ) (2690710330,2690710333) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (15822443/16777216:ℚ) (9113149182957,9113149182966) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw86,pw65,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw182.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(-78451/131072:ℚ), (175473/262144:ℚ), (-16350527/16777216:ℚ)]

private def mixed_01101010100 : ℚ := (57127/32768:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 2 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt38 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw66,pw182,pw92] (by decide +kernel) (gx:=gap26Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def box_0110101010100 : RayRectangle := box_011010101010.half false false

private def pw197 := cornerPower qLo qHi (32519065/33554432:ℚ) (9515371345580,9515371345586) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (2083943/33554432:ℚ) (122226599232,122226599239) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (13209/33554432:ℚ) (40122958,40122961) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw197,pw198,pw199,pw197]⟩

private def pw200 := cornerPower qLo qHi (32633445/33554432:ℚ) (9568472395661,9568472395667) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (920987/33554432:ℚ) (33503237373,33503237377) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (396699/33554432:ℚ) (8816973718,8816973721) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (33157733/33554432:ℚ) (9813266003462,9813266003467) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw196,pw3,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (4125421/4194304:ℚ) (9740954992636,9740954992641) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (199955/4194304:ℚ) (80373200123,80373200129) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (3347/4194304:ℚ) (122964436,122964439) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (4059885/4194304:ℚ) (9496834000139,9496834000146) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw196,pw86,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw209 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw209.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := 4*(pw196.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw196 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010100 : Fin 3 → ℚ := ![(-40825/131072:ℚ), (433/16384:ℚ), (-16200023/16777216:ℚ)]

private def mixed_0110101010100 : ℚ := (-140509/8192:ℚ)

private def form_0110101010100 : CornerBilinear := cornerBilinearOf 2 shift_0110101010100 mixed_0110101010100

private theorem check_0110101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010100) (cross:=mixed_0110101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010100) (ps:=profiles) box_0110101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw87,pw182,pw92] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_0110101010101 : RayRectangle := box_011010101010.half false true

private def box_01101010101010 : RayRectangle := box_0110101010101.half true false

private def pw210 := cornerPower qLo qHi (32807461/33554432:ℚ) (9649468508272,9649468508277) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (1271259/33554432:ℚ) (55840677899,55840677904) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (222683/33554432:ℚ) (3530629073,3530629076) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw196,pw196,![pw210,pw211,pw212,pw210]⟩

private def pw213 := cornerPower qLo qHi (33257857/33554432:ℚ) (9860273720198,9860273720202) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (820863/33554432:ℚ) (27916815714,27916815718) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (296575/33554432:ℚ) (5560280170,5560280173) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (32733569/33554432:ℚ) (9615044541928,9615044541933) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw196,![pw213,pw214,pw215,pw216]⟩

private def gap29Cap : ℚ := 4*(pw208.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw208 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := 4*(pw208.cert.values.hi)

private theorem gap30 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_uniform pw208 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101010 : Fin 3 → ℚ := ![(-37835/262144:ℚ), (-62289/262144:ℚ), (-1009763/1048576:ℚ)]

private def mixed_01101010101010 : ℚ := (-150417/4096:ℚ)

private def form_01101010101010 : CornerBilinear := cornerBilinearOf 2 shift_01101010101010 mixed_01101010101010

private theorem check_01101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101010) (cross:=mixed_01101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101010) (ps:=profiles) box_01101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt17 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw87,pw182,pw92] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_01101010101011 : RayRectangle := box_0110101010101.half true true

private def pw217 := cornerPower qLo qHi (33418247/33554432:ℚ) (9935748652630,9935748652634) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (1184761/33554432:ℚ) (49939663695,49939663699) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (136185/33554432:ℚ) (1619462912,1619462915) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (32369671/33554432:ℚ) (9446179402772,9446179402779) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw86,![pw217,pw218,pw219,pw220]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw209.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101011 : Fin 3 → ℚ := ![(-223769/262144:ℚ), (50877/131072:ℚ), (-16320251/16777216:ℚ)]

private def mixed_01101010101011 : ℚ := (35517/4096:ℚ)

private def form_01101010101011 : CornerBilinear := cornerBilinearOf 2 shift_01101010101011 mixed_01101010101011

private theorem check_01101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101011) (cross:=mixed_01101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101011) (ps:=profiles) box_01101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt44 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw87,pw182,pw92] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_0110101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010101 :=
  adaptiveCornerCheck_split box_0110101010101 true check_01101010101010 check_01101010101011

private theorem check_011010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_split box_011010101010 false check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def box_0110101010110 : RayRectangle := box_011010101011.half false false

private def pw221 := cornerPower qLo qHi (16555231/16777216:ℚ) (9791101328864,9791101328869) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (1270561/16777216:ℚ) (167376272291,167376272298) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (40159/16777216:ℚ) (701315000,701315003) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (15768799/16777216:ℚ) (9064227204308,9064227204317) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw196,pw65,![pw221,pw222,pw223,pw224]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw182.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010110 : Fin 3 → ℚ := ![(-144731/131072:ℚ), (484497/524288:ℚ), (-2083833/2097152:ℚ)]

private def mixed_0110101010110 : ℚ := (67303/8192:ℚ)

private def form_0110101010110 : CornerBilinear := cornerBilinearOf 2 shift_0110101010110 mixed_0110101010110

private theorem check_0110101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010110) (cross:=mixed_0110101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010110) (ps:=profiles) box_0110101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt41 pt44 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw76,pw182,pw92] (by decide +kernel) (gx:=gap27Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_0110101010111 : RayRectangle := box_011010101011.half false true

private def box_01101010101110 : RayRectangle := box_0110101010111.half false false

private def pw225 := cornerPower qLo qHi (16609487/16777216:ℚ) (9842008500113,9842008500117) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (692017/16777216:ℚ) (63893393736,63893393741) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (36657/16777216:ℚ) (606886463,606886466) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (16216271/16777216:ℚ) (9475275439878,9475275439884) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw208,pw86,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (16665117/16777216:ℚ) (9894305960564,9894305960568) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (1160675/16777216:ℚ) (145020304706,145020304713) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (18973/16777216:ℚ) (213685487,213685490) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (15747613/16777216:ℚ) (9044932887758,9044932887767) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw208,pw65,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw234 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw234.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw234 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101110 : Fin 3 → ℚ := ![(-5023/8192:ℚ), (204431/262144:ℚ), (-8270969/8388608:ℚ)]

private def mixed_01101010101110 : ℚ := (-2083/2048:ℚ)

private def form_01101010101110 : CornerBilinear := cornerBilinearOf 2 shift_01101010101110 mixed_01101010101110

private theorem check_01101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101110) (cross:=mixed_01101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101110) (ps:=profiles) box_01101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw76,pw182,pw100] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_01101010101111 : RayRectangle := box_0110101010111.half false true

private def box_011010101011110 : RayRectangle := box_01101010101111.half true false

private def box_0110101010111100 : RayRectangle := box_011010101011110.half false false

private def pw235 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (8322409/8388608:ℚ) (9875211129101,9875211129105) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (459415/8388608:ℚ) (100136869140,100136869146) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (663/8388608:ℚ) (3149228,3149231) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (7994729/8388608:ℚ) (9266083940888,9266083940896) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw208,pw235,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (33320499/33554432:ℚ) (9889725967535,9889725967539) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1282509/33554432:ℚ) (56625930573,56625930578) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (102861/33554432:ℚ) (1038001789,1038001792) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (32402995/33554432:ℚ) (9461597285965,9461597285971) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw233,pw86,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower qLo qHi (33409673/33554432:ℚ) (9931708601976,9931708601979) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (1717623/33554432:ℚ) (89969532559,89969532565) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (13687/33554432:ℚ) (42448477,42448480) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (31967881/33554432:ℚ) (9261016601591,9261016601599) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw233,pw235,![pw244,pw245,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw249 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw249.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw249 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw182.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010111100 : Fin 3 → ℚ := ![(1035/65536:ℚ), (77229/131072:ℚ), (-4107359/4194304:ℚ)]

private def mixed_0110101010111100 : ℚ := (-1157/64:ℚ)

private def form_0110101010111100 : CornerBilinear := cornerBilinearOf 2 shift_0110101010111100 mixed_0110101010111100

private theorem check_0110101010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010111100) (cross:=mixed_0110101010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010111100) (ps:=profiles) box_0110101010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw87,pw182,pw100] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_0110101010111101 : RayRectangle := box_011010101011110.half false true

private theorem check_0110101010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_0110101010111101) (main:=2) ![(0:ℚ), (1/256:ℚ), (1:ℚ)] ![(81/524288:ℚ), (8247/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_011010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011110 :=
  adaptiveCornerCheck_split box_011010101011110 false check_0110101010111100 check_0110101010111101

private def box_011010101011111 : RayRectangle := box_01101010101111.half true true

private theorem check_011010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_011010101011111) (main:=2) ![(0:ℚ), (1959/262144:ℚ), (1:ℚ)] ![(121/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_01101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101111 :=
  adaptiveCornerCheck_split box_01101010101111 true check_011010101011110 check_011010101011111

private theorem check_0110101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010111 :=
  adaptiveCornerCheck_split box_0110101010111 false check_01101010101110 check_01101010101111

private theorem check_011010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_split box_011010101011 false check_0110101010110 check_0110101010111

private theorem check_01101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw250 := cornerPower qLo qHi (33220989/33554432:ℚ) (9842954735679,9842954735683) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (4527747/33554432:ℚ) (418111633354,418111633366) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (715133/33554432:ℚ) (22436349937,22436349941) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (30075261/33554432:ℚ) (8407175460332,8407175460345) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw86,pw41,![pw250,pw251,pw252,pw253]⟩

private def shift_01101010110 : Fin 3 → ℚ := ![(-19841/32768:ℚ), (145457/262144:ℚ), (-16230463/16777216:ℚ)]

private def mixed_01101010110 : ℚ := (60779/32768:ℚ)

private def form_01101010110 : CornerBilinear := cornerBilinearOf 2 shift_01101010110 mixed_01101010110

private theorem check_01101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010110) (cross:=mixed_01101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010110) (ps:=profiles) box_01101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt41 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw44,pw182,pw100] (by decide +kernel) (gx:=gap26Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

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

private def pw254 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (31798553/33554432:ℚ) (9183388538667,9183388538675) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (8047335/33554432:ℚ) (1040323054907,1040323054926) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (2438425/33554432:ℚ) (156782477389,156782477397) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (29701401/33554432:ℚ) (8242137409647,8242137409661) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw41,pw254,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (16573043/16777216:ℚ) (9807803179755,9807803179759) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (3349901/16777216:ℚ) (778073956755,778073956772) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (844403/16777216:ℚ) (87588890886,87588890892) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (14475891/16777216:ℚ) (7914877088785,7914877088800) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw65,pw254,![pw259,pw260,pw261,pw262]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw66.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101100 : Fin 3 → ℚ := ![(-103879/262144:ℚ), (221073/524288:ℚ), (-15897113/16777216:ℚ)]

private def mixed_0110101100 : ℚ := (38853/65536:ℚ)

private def form_0110101100 : CornerBilinear := cornerBilinearOf 2 shift_0110101100 mixed_0110101100

private theorem check_0110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101100) (cross:=mixed_0110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101100) (ps:=profiles) box_0110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt55 pt39 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw42,pw76,pw88] (by decide +kernel) (gx:=gap7Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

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

private def pw263 := cornerPower qLo qHi (31207689/33554432:ℚ) (8914402790295,8914402790305) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (10735351/33554432:ℚ) (1642663985044,1642663985067) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (3944713/33554432:ℚ) (336051403193,336051403204) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (29110537/33554432:ℚ) (7983775739322,7983775739337) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw254,pw15,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (32676705/33554432:ℚ) (9588584314800,9588584314806) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (13460639/33554432:ℚ) (2351096177411,2351096177437) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (5413729/33554432:ℚ) (555019321817,555019321830) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (26385249/33554432:ℚ) (6831999620780,6831999620800) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw254,pw139,![pw267,pw268,pw269,pw270]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw44.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw271 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_011011000 : Fin 3 → ℚ := ![(-264575/1048576:ℚ), (689411/2097152:ℚ), (-7715947/8388608:ℚ)]

private def mixed_011011000 : ℚ := (20425/131072:ℚ)

private def form_011011000 : CornerBilinear := cornerBilinearOf 2 shift_011011000 mixed_011011000

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011000) (cross:=mixed_011011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011000) (ps:=profiles) box_011011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt32 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw271,pw44,pw67] (by decide +kernel) (gx:=gap37Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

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

private def pw272 := cornerPower qLo qHi (29636169/33554432:ℚ) (8213465048980,8213465048994) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (24889783/33554432:ℚ) (6228518321799,6228518321822) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (12858953/33554432:ℚ) (2186718766646,2186718766671) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (25441865/33554432:ℚ) (6448905384873,6448905384895) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw7,pw123,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (32025579/33554432:ℚ) (9287523182193,9287523182201) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (22500373/33554432:ℚ) (5307788788104,5307788788130) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (11054059/33554432:ℚ) (1720626168051,1720626168075) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (23636971/33554432:ℚ) (5738986010280,5738986010304) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw139,pw123,![pw276,pw277,pw278,pw279]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw280 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_01110000 : Fin 3 → ℚ := ![(-354483/2097152:ℚ), (37445/131072:ℚ), (-14926433/16777216:ℚ)]

private def mixed_01110000 : ℚ := (12445/262144:ℚ)

private def form_01110000 : CornerBilinear := cornerBilinearOf 2 shift_01110000 mixed_01110000

private theorem check_01110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110000) (cross:=mixed_01110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110000) (ps:=profiles) box_01110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt59 pt30 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw113,pw280,pw53] (by decide +kernel) (gx:=gap17Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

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

private def pw281 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw281,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (27595333/33554432:ℚ) (7335236050123,7335236050142) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (10818117/33554432:ℚ) (1662781790702,1662781790725) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (14347707/33554432:ℚ) (2601360365740,2601360365767) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (35983941/33554432:ℚ) (11171657537382,11171657537393) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw284,pw285,pw286,pw287]⟩

private def shift_10000 : Fin 3 → ℚ := ![(130079/2097152:ℚ), (752545/8388608:ℚ), (-14437197/16777216:ℚ)]

private def mixed_10000 : ℚ := (82837/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw131,pw17,pw45] (by decide +kernel) (gx:=gap16Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw288 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw288,pw288,pw289,pw290]⟩

private def pw291 := cornerPower qLo qHi (8021843/8388608:ℚ) (9315942009140,9315942009148) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (3827539/8388608:ℚ) (2883313674201,2883313674228) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (4561069/8388608:ℚ) (3806992833852,3806992833879) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw291,pw292,pw293,pw291]⟩

private def pw294 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-169489/1048576:ℚ), (1215603/8388608:ℚ), (-13499083/16777216:ℚ)]

private def mixed_10001 : ℚ := (-380221/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw113,pw294,pw102] (by decide +kernel) (gx:=gap18Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def pw295 := cornerPower qLo qHi (25578969/33554432:ℚ) (6504073690637,6504073690659) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (8801753/33554432:ℚ) (1199086079488,1199086079508) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (12169767/33554432:ℚ) (2003896683514,2003896683539) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (38161881/33554432:ℚ) (12262175186181,12262175186200) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw41,pw7,![pw295,pw296,pw297,pw298]⟩

private def pw299 := cornerPower qLo qHi (14824099/16777216:ℚ) (8218749555262,8218749555275) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (2241187/16777216:ℚ) (411490230202,411490230214) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (4050269/16777216:ℚ) (1051245238230,1051245238249) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (16921251/16777216:ℚ) (10136412758031,10136412758035) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw41,pw15,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw304 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(316361/2097152:ℚ), (15161/4194304:ℚ), (-3789855/4194304:ℚ)]

private def mixed_1001000 : ℚ := (54957/262144:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 2 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw303,pw18,pw304] (by decide +kernel) (gx:=gap22Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half false true

private def pw305 := cornerPower qLo qHi (15959565/16777216:ℚ) (9238642091296,9238642091304) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (3376653/16777216:ℚ) (787945299923,787945299940) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (5011955/16777216:ℚ) (1473499506270,1473499506292) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw305,pw306,pw307,pw305]⟩

private def pw308 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_1001001 : Fin 3 → ℚ := ![(-107087/524288:ℚ), (379643/4194304:ℚ), (-14414711/16777216:ℚ)]

private def mixed_1001001 : ℚ := (-31821/65536:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 2 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt62 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw149,pw308,pw77] (by decide +kernel) (gx:=gap23Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw309 := cornerPower qLo qHi (2003759/2097152:ℚ) (9303415803181,9303415803188) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (168751/2097152:ℚ) (184265107871,184265107879) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (355537/2097152:ℚ) (600340870098,600340870112) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw41,pw41,![pw309,pw310,pw311,pw309]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(64953/2097152:ℚ), (-244047/2097152:ℚ), (-15662675/16777216:ℚ)]

private def mixed_10010100 : ℚ := (-70747/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt14 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw174,pw42,pw93] (by decide +kernel) (gx:=gap22Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw312 := cornerPower qLo qHi (15752553/16777216:ℚ) (9049430441890,9049430441899) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (23913/16777216:ℚ) (308361877,308361880) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (1024663/16777216:ℚ) (119024253253,119024253259) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (16801129/16777216:ℚ) (10022600296414,10022600296417) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw3,pw65,![pw312,pw313,pw314,pw315]⟩

private def pw316 := cornerPower qLo qHi (30929311/33554432:ℚ) (8788698936675,8788698936686) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (1569183/33554432:ℚ) (77961277314,77961277319) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (4722273/33554432:ℚ) (446938569513,446938569525) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (33026463/33554432:ℚ) (9751761095640,9751761095645) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw65,pw41,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower qLo qHi (32318693/33554432:ℚ) (9422611575080,9422611575087) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (861413/33554432:ℚ) (30133957340,30133957344) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (3332891/33554432:ℚ) (257273758522,257273758532) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw320,pw321,pw322,pw320]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(252021/1048576:ℚ), (-178919/524288:ℚ), (-504197/524288:ℚ)]

private def mixed_1001010100 : ℚ := (2129/8192:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw87,pw174,pw183] (by decide +kernel) (gx:=gap24Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw323 := cornerPower qLo qHi (32355717/33554432:ℚ) (9439726117703,9439726117709) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (150139/33554432:ℚ) (1890239109,1890239112) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (1198715/33554432:ℚ) (50875120305,50875120310) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (33404293/33554432:ℚ) (9929173867012,9929173867016) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw86,![pw323,pw324,pw325,pw326]⟩

private def pw327 := cornerPower qLo qHi (15894739/16777216:ℚ) (9179234935780,9179234935789) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (166099/16777216:ℚ) (6655425860,6655425863) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (1406765/16777216:ℚ) (196693721299,196693721308) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (16419027/16777216:ℚ) (9663734115016,9663734115022) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw86,pw65,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower qLo qHi (16312739/16777216:ℚ) (9564770173461,9564770173466) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (59811/16777216:ℚ) (1318586868,1318586871) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (988765/16777216:ℚ) (112483187518,112483187525) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw331,pw332,pw333,pw331]⟩

private def shift_100101010100 : Fin 3 → ℚ := ![(134569/262144:ℚ), (-326323/524288:ℚ), (-2053639/2097152:ℚ)]

private def mixed_100101010100 : ℚ := (14611/16384:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 2 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw76,pw183] (by decide +kernel) (gx:=gap28Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def pw334 := cornerPower qLo qHi (16243453/16777216:ℚ) (9500461142219,9500461142225) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (9475/16777216:ℚ) (71091687,71091690) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (795907/16777216:ℚ) (79750863252,79750863257) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (16505597/16777216:ℚ) (9744616266610,9744616266615) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw196,pw86,![pw334,pw335,pw336,pw337]⟩

private def pw338 := cornerPower qLo qHi (33266257/33554432:ℚ) (9864221246816,9864221246820) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (288175/33554432:ℚ) (5312747029,5312747032) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (812463/33554432:ℚ) (27465386322,27465386326) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (32741969/33554432:ℚ) (9618955550899,9618955550904) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw196,pw3,![pw338,pw339,pw340,pw341]⟩

private def gap39Cap : ℚ := 4*(pw196.cert.values.hi)

private theorem gap39 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_uniform pw196 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010 : Fin 3 → ℚ := ![(-70689/262144:ℚ), (-53419/524288:ℚ), (-1009763/1048576:ℚ)]

private def mixed_1001010101010 : ℚ := (-50411/2048:ℚ)

private def form_1001010101010 : CornerBilinear := cornerBilinearOf 2 shift_1001010101010 mixed_1001010101010

private theorem check_1001010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010) (cross:=mixed_1001010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010) (ps:=profiles) box_1001010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt17 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw87,pw92] (by decide +kernel) (gx:=gap30Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private def pw342 := cornerPower qLo qHi (16739267/16777216:ℚ) (9964172877494,9964172877497) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (37949/16777216:ℚ) (641136795,641136798) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (562237/16777216:ℚ) (45972334026,45972334031) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (16214979/16777216:ℚ) (9474078941168,9474078941174) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw86,pw3,![pw342,pw343,pw344,pw345]⟩

private def shift_1001010101011 : Fin 3 → ℚ := ![(49867/262144:ℚ), (-90679/262144:ℚ), (-4069191/4194304:ℚ)]

private def mixed_1001010101011 : ℚ := (-73705/8192:ℚ)

private def form_1001010101011 : CornerBilinear := cornerBilinearOf 2 shift_1001010101011 mixed_1001010101011

private theorem check_1001010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011) (cross:=mixed_1001010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011) (ps:=profiles) box_1001010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt76 pt74 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw87,pw92] (by decide +kernel) (gx:=gap31Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_100101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 false check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw346 := cornerPower qLo qHi (16477235/16777216:ℚ) (9718090314881,9718090314886) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (224307/16777216:ℚ) (10714579081,10714579085) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (1348557/16777216:ℚ) (183951305225,183951305233) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (15952947/16777216:ℚ) (9232570812617,9232570812625) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw65,pw86,![pw346,pw347,pw348,pw349]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(395519/524288:ℚ), (-511935/524288:ℚ), (-16555493/16777216:ℚ)]

private def mixed_100101010110 : ℚ := (200223/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt74 pt71 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw66,pw92] (by decide +kernel) (gx:=gap32Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def box_1001010101110 : RayRectangle := box_100101010111.half true false

private def pw350 := cornerPower qLo qHi (16518743/16777216:ℚ) (9756920293438,9756920293443) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (3671/16777216:ℚ) (15817557,15817560) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (782761/16777216:ℚ) (77673187752,77673187758) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (16256599/16777216:ℚ) (9512650525319,9512650525325) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw86,pw196,![pw350,pw351,pw352,pw353]⟩

private def pw354 := cornerPower qLo qHi (33294499/33554432:ℚ) (9877497670975,9877497670978) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (264355/33554432:ℚ) (4633749341,4633749344) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (2357085/33554432:ℚ) (148574553728,148574553736) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (31721635/33554432:ℚ) (9148205357330,9148205357338) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw65,pw196,![pw354,pw355,pw356,pw357]⟩

private def shift_1001010101110 : Fin 3 → ℚ := ![(169627/262144:ℚ), (-221843/262144:ℚ), (-4121811/4194304:ℚ)]

private def mixed_1001010101110 : ℚ := (71979/8192:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt79 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw76,pw92] (by decide +kernel) (gx:=gap32Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half true true

private def box_10010101011110 : RayRectangle := box_1001010101111.half true false

private def box_100101010111100 : RayRectangle := box_10010101011110.half false false

private def pw358 := cornerPower qLo qHi (33276191/33554432:ℚ) (9868890419563,9868890419567) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (16097/33554432:ℚ) (54891059,54891062) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (1326817/33554432:ℚ) (59757787464,59757787469) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (32489759/33554432:ℚ) (9501783558697,9501783558703) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw86,pw208,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (33142879/33554432:ℚ) (9806299189056,9806299189061) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (112735/33554432:ℚ) (1200306981,1200306984) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (1984417/33554432:ℚ) (113104708142,113104708149) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (32094303/33554432:ℚ) (9319131599818,9319131599825) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw235,pw196,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower qLo qHi (4167593/4194304:ℚ) (9899251443768,9899251443771) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (6057/4194304:ℚ) (314824713,314824716) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (223319/4194304:ℚ) (95758869288,95758869294) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (4003753/4194304:ℚ) (9289566384202,9289566384210) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw235,pw208,![pw366,pw367,pw368,pw369]⟩

private def shift_100101010111100 : Fin 3 → ℚ := ![(238431/262144:ℚ), (-189313/131072:ℚ), (-8345127/8388608:ℚ)]

private def mixed_100101010111100 : ℚ := (5105/256:ℚ)

private def form_100101010111100 : CornerBilinear := cornerBilinearOf 2 shift_100101010111100 mixed_100101010111100

private theorem check_100101010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111100) (cross:=mixed_100101010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111100) (ps:=profiles) box_100101010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw87,pw92] (by decide +kernel) (gx:=gap35Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_100101010111101 : RayRectangle := box_10010101011110.half false true

private theorem check_100101010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101010111101) (main:=2) ![(1959/262144:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_split box_10010101011110 false check_100101010111100 check_100101010111101

private def box_10010101011111 : RayRectangle := box_1001010101111.half true true

private def box_100101010111110 : RayRectangle := box_10010101011111.half false false

private def box_1001010101111100 : RayRectangle := box_100101010111110.half true false

private def pw370 := cornerPower qLo qHi (33381259/33554432:ℚ) (9918324320673,9918324320677) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (42101/33554432:ℚ) (251940910,251940913) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (1221749/33554432:ℚ) (52433256589,52433256594) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (32463755/33554432:ℚ) (9489732752470,9489732752477) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw86,pw233,![pw370,pw371,pw372,pw373]⟩

private def pw374 := cornerPower qLo qHi (33446407/33554432:ℚ) (9949021850985,9949021850989) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (23047/33554432:ℚ) (96950233,96950236) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (1680889/33554432:ℚ) (86938981769,86938981775) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (32004615/33554432:ℚ) (9277889043411,9277889043418) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw235,pw233,![pw374,pw375,pw376,pw377]⟩

private def shift_1001010101111100 : Fin 3 → ℚ := ![(196401/262144:ℚ), (-19171/32768:ℚ), (-16577625/16777216:ℚ)]

private def mixed_1001010101111100 : ℚ := (-595/1024:ℚ)

private def form_1001010101111100 : CornerBilinear := cornerBilinearOf 2 shift_1001010101111100 mixed_1001010101111100

private theorem check_1001010101111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101111100) (cross:=mixed_1001010101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101111100) (ps:=profiles) box_1001010101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt84 pt83 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw87,pw100] (by decide +kernel) (gx:=gap35Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_1001010101111101 : RayRectangle := box_100101010111110.half true true

private theorem check_1001010101111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111101 :=
  adaptiveCornerCheck_omitted (r:=box_1001010101111101) (main:=2) ![⟨(58612799235,58612799240),
    (1316872427980,1316872428031),
    (1669361864012,1669361864069)⟩,⟨(508052633,508052636),
    (390184423104,390184423130),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9418247408409,9418247408416),
    (9723070854223,9723070854231),
    (9839129798638,9839129798644)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111110 :=
  adaptiveCornerCheck_split box_100101010111110 true check_1001010101111100 check_1001010101111101

private def box_100101010111111 : RayRectangle := box_10010101011111.half false true

private theorem check_100101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101010111111) (main:=2) ![(1959/262144:ℚ), (0:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw378 := cornerPower qLo qHi (16588065/16777216:ℚ) (9821897084742,9821897084746) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (859425/16777216:ℚ) (90071420290,90071420296) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (2286303/16777216:ℚ) (424696297608,424696297620) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (15539489/16777216:ℚ) (8856200402985,8856200402996) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw41,pw65,![pw378,pw379,pw380,pw381]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(464535/1048576:ℚ), (-307101/524288:ℚ), (-8173409/8388608:ℚ)]

private def mixed_1001010110 : ℚ := (68349/16384:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt71 pt68 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw76,pw44,pw92] (by decide +kernel) (gx:=gap25Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def box_100101011100 : RayRectangle := box_10010101110.half false false

private def pw382 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (16369289/16777216:ℚ) (9617376643171,9617376643177) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (640649/16777216:ℚ) (56541208204,56541208209) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (1980791/16777216:ℚ) (338331961432,338331961443) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (15845001/16777216:ℚ) (9133750526605,9133750526614) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw382,pw65,![pw383,pw384,pw385,pw386]⟩

private def pw387 := cornerPower qLo qHi (1041931/1048576:ℚ) (9899744630444,9899744630448) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (26123/1048576:ℚ) (28733650525,28733650529) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (104949/1048576:ℚ) (260397754974,260397754983) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (976395/1048576:ℚ) (8931137808178,8931137808187) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw382,pw86,![pw387,pw388,pw389,pw390]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw87.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011100 : Fin 3 → ℚ := ![(169529/524288:ℚ), (-176615/524288:ℚ), (-16103513/16777216:ℚ)]

private def mixed_100101011100 : ℚ := (32563/16384:ℚ)

private def form_100101011100 : CornerBilinear := cornerBilinearOf 2 shift_100101011100 mixed_100101011100

private theorem check_100101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011100) (cross:=mixed_100101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011100) (ps:=profiles) box_100101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt78 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw87,pw66,pw100] (by decide +kernel) (gx:=gap40Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_100101011101 : RayRectangle := box_10010101110.half false true

private theorem check_100101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011101 :=
  adaptiveCornerCheck_omitted (r:=box_100101011101) (main:=2) ![⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_split box_10010101110 false check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_omitted (r:=box_10010101111) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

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

private def pw391 := cornerPower qLo qHi (30929125/33554432:ℚ) (8788615167254,8788615167265) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (5763301/33554432:ℚ) (612885187864,612885187878) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (8916763/33554432:ℚ) (1224014193001,1224014193021) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (33026277/33554432:ℚ) (9751674048961,9751674048966) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw254,pw15,![pw391,pw392,pw393,pw394]⟩

private def pw395 := cornerPower qLo qHi (33003911/33554432:ℚ) (9741209010457,9741209010462) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (3643783/33554432:ℚ) (296335239230,296335239240) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (6841977/33554432:ℚ) (804405755610,804405755627) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (30906759/33554432:ℚ) (8778544267976,8778544267986) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw254,pw41,![pw395,pw396,pw397,pw398]⟩

private def shift_100101100 : Fin 3 → ℚ := ![(441969/1048576:ℚ), (-494557/1048576:ℚ), (-4120415/4194304:ℚ)]

private def mixed_100101100 : ℚ := (42145/16384:ℚ)

private def form_100101100 : CornerBilinear := cornerBilinearOf 2 shift_100101100 mixed_100101100

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101100) (cross:=mixed_100101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101100) (ps:=profiles) box_100101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw44,pw303,pw183] (by decide +kernel) (gx:=gap36Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100101101 : RayRectangle := box_10010110.half false true

private def box_1001011010 : RayRectangle := box_100101101.half true false

private def pw399 := cornerPower qLo qHi (15977309/16777216:ℚ) (9254927504937,9254927504944) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (2345821/16777216:ℚ) (442352385755,442352385768) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (3945635/16777216:ℚ) (1008527710056,1008527710074) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw254,pw254,![pw399,pw400,pw401,pw399]⟩

private def pw402 := cornerPower qLo qHi (32932299/33554432:ℚ) (9707729703153,9707729703158) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (5669323/33554432:ℚ) (597120983241,597120983256) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (9010741/33554432:ℚ) (1244523886845,1244523886865) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (30835147/33554432:ℚ) (8746327696417,8746327696428) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw15,pw254,![pw402,pw403,pw404,pw405]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw44.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011010 : Fin 3 → ℚ := ![(107867/1048576:ℚ), (-13889/1048576:ℚ), (-7715877/8388608:ℚ)]

private def mixed_1001011010 : ℚ := (3081/16384:ℚ)

private def form_1001011010 : CornerBilinear := cornerBilinearOf 2 shift_1001011010 mixed_1001011010

private theorem check_1001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011010) (cross:=mixed_1001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011010) (ps:=profiles) box_1001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt91 pt67 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw54,pw55,pw92] (by decide +kernel) (gx:=gap41Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_1001011011 : RayRectangle := box_100101101.half true true

private def box_10010110110 : RayRectangle := box_1001011011.half true false

private def pw406 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (16237949/16777216:ℚ) (9495359374265,9495359374272) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (2082173/16777216:ℚ) (366186299593,366186299604) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (3684995/16777216:ℚ) (904994919621,904994919639) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (15713661/16777216:ℚ) (9014044094764,9014044094773) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw254,pw406,![pw407,pw408,pw409,pw410]⟩

private def pw411 := cornerPower qLo qHi (33445897/33554432:ℚ) (9948781404660,9948781404663) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (5134345/33554432:ℚ) (510312015400,510312015413) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (8497143/33554432:ℚ) (1133982568809,1133982568828) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (30300169/33554432:ℚ) (8507040271729,8507040271741) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw15,pw406,![pw411,pw412,pw413,pw414]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw174.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw174 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010110110 : Fin 3 → ℚ := ![(116987/1048576:ℚ), (-10019/262144:ℚ), (-15510315/16777216:ℚ)]

private def mixed_10010110110 : ℚ := (3841/16384:ℚ)

private def form_10010110110 : CornerBilinear := cornerBilinearOf 2 shift_10010110110 mixed_10010110110

private theorem check_10010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110110) (cross:=mixed_10010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110110) (ps:=profiles) box_10010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt93 pt92 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw44,pw303,pw100] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_10010110111 : RayRectangle := box_1001011011.half true true

private def box_100101101110 : RayRectangle := box_10010110111.half false false

private theorem check_100101101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101110 :=
  adaptiveCornerCheck_omitted (r:=box_100101101110) (main:=2) ![⟨(799522910413,799522910430),
    (3756064194031,3756064194101),
    (4110497302741,4110497302810)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100101101111 : RayRectangle := box_10010110111.half false true

private theorem check_100101101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100101101111) (main:=2) ![(46077/524288:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (27741/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110111 :=
  adaptiveCornerCheck_split box_10010110111 false check_100101101110 check_100101101111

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

private def pw415 := cornerPower qLo qHi (8152851/8388608:ℚ) (9558231353315,9558231353321) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (550675/8388608:ℚ) (133448903084,133448903091) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (1284333/8388608:ℚ) (510782644575,510782644589) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (7890707/8388608:ℚ) (9075723025682,9075723025691) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw41,pw382,![pw415,pw416,pw417,pw418]⟩

private def pw419 := cornerPower qLo qHi (8132357/8388608:ℚ) (9520177886639,9520177886645) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (792325/8388608:ℚ) (237548209511,237548209520) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (1566971/8388608:ℚ) (700084481949,700084481964) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (7870213/8388608:ℚ) (9038391057478,9038391057487) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw406,pw41,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (8268047/8388608:ℚ) (9773168769874,9773168769878) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (665871/8388608:ℚ) (180329209324,180329209331) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (1431281/8388608:ℚ) (606462961599,606462961614) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (7743759/8388608:ℚ) (8809301191567,8809301191578) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw406,pw382,![pw423,pw424,pw425,pw426]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw66.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw76.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110000 : Fin 3 → ℚ := ![(22251/131072:ℚ), (-15243/131072:ℚ), (-984177/1048576:ℚ)]

private def mixed_100101110000 : ℚ := (2125/4096:ℚ)

private def form_100101110000 : CornerBilinear := cornerBilinearOf 2 shift_100101110000 mixed_100101110000

private theorem check_100101110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110000) (cross:=mixed_100101110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110000) (ps:=profiles) box_100101110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw66,pw44,pw100] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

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

private def pw427 := cornerPower qLo qHi (1858653/2097152:ℚ) (8258437624682,8258437624696) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (547933/2097152:ℚ) (1191575245635,1191575245655) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (762787/2097152:ℚ) (2012993016982,2012993017007) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (2120797/2097152:ℚ) (10179289967153,10179289967157) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw15,pw139,![pw427,pw428,pw429,pw430]⟩

private def pw431 := cornerPower qLo qHi (234723/262144:ℚ) (8393570141471,8393570141484) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (103651/262144:ℚ) (2297805827269,2297805827295) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (125725/262144:ℚ) (3120394448788,3120394448815) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (267491/262144:ℚ) (10325211018489,10325211018494) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw139,pw7,![pw431,pw432,pw433,pw434]⟩

private def pw435 := cornerPower qLo qHi (31960369/33554432:ℚ) (9257567630668,9257567630675) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (10988849/33554432:ℚ) (1704566101408,1704566101431) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (14176975/33554432:ℚ) (2552468650680,2552468650707) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw139,pw139,![pw435,pw436,pw437,pw435]⟩

private def shift_10011000 : Fin 3 → ℚ := ![(557101/2097152:ℚ), (-500543/2097152:ℚ), (-16310475/16777216:ℚ)]

private def mixed_10011000 : ℚ := (113645/131072:ℚ)

private def form_10011000 : CornerBilinear := cornerBilinearOf 2 shift_10011000 mixed_10011000

private theorem check_10011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011000) (cross:=mixed_10011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011000) (ps:=profiles) box_10011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt98 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw280,pw16,pw93] (by decide +kernel) (gx:=gap20Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10011001 : RayRectangle := box_1001100.half true true

private def box_100110010 : RayRectangle := box_10011001.half false false

private def pw438 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (15474123/16777216:ℚ) (8797228295659,8797228295669) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (4988363/16777216:ℚ) (1462521389029,1462521389051) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (6545973/16777216:ℚ) (2249849226707,2249849226732) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (16522699/16777216:ℚ) (9760624041637,9760624041642) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw438,pw139,![pw439,pw440,pw441,pw442]⟩

private def pw443 := cornerPower qLo qHi (2057183/2097152:ℚ) (9699615003951,9699615003956) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (484319/2097152:ℚ) (979882273122,979882273140) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (695329/2097152:ℚ) (1738226098577,1738226098600) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (1926111/2097152:ℚ) (8738519477814,8738519477825) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw438,pw15,![pw443,pw444,pw445,pw446]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw42.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110010 : Fin 3 → ℚ := ![(240389/524288:ℚ), (-469765/1048576:ℚ), (-8616043/8388608:ℚ)]

private def mixed_100110010 : ℚ := (13375/8192:ℚ)

private def form_100110010 : CornerBilinear := cornerBilinearOf 2 shift_100110010 mixed_100110010

private theorem check_100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110010) (cross:=mixed_100110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110010) (ps:=profiles) box_100110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt67 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw55,pw280,pw183] (by decide +kernel) (gx:=gap45Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100110011 : RayRectangle := box_10011001.half false true

private def box_1001100110 : RayRectangle := box_100110011.half true false

private def pw447 := cornerPower qLo qHi (31925547/33554432:ℚ) (9241586063215,9241586063223) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (8856875/33554432:ℚ) (1211010004183,1211010004203) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (12114645/33554432:ℚ) (1989529854014,1989529854039) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw438,pw438,![pw447,pw448,pw449,pw447]⟩

private def pw450 := cornerPower qLo qHi (32932409/33554432:ℚ) (9707781096597,9707781096602) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (9863737/33554432:ℚ) (1436356065374,1436356065395) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (13204935/33554432:ℚ) (2280702265483,2280702265509) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (30835257/33554432:ℚ) (8746377149327,8746377149338) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw139,pw438,![pw450,pw451,pw452,pw453]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw55.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw55.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001100110 : Fin 3 → ℚ := ![(68019/1048576:ℚ), (22485/524288:ℚ), (-15132051/16777216:ℚ)]

private def mixed_1001100110 : ℚ := (5261/65536:ℚ)

private def form_1001100110 : CornerBilinear := cornerBilinearOf 2 shift_1001100110 mixed_1001100110

private theorem check_1001100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100110) (cross:=mixed_1001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100110) (ps:=profiles) box_1001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt103 pt100 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw149,pw308,pw92] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_1001100111 : RayRectangle := box_100110011.half true true

private def box_10011001110 : RayRectangle := box_1001100111.half false false

private def pw454 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (32428605/33554432:ℚ) (9473452468538,9473452468545) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (9359933/33554432:ℚ) (1321826660809,1321826660830) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (12660163/33554432:ℚ) (2133381780613,2133381780638) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (31380029/33554432:ℚ) (8992554069418,8992554069428) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw454,pw438,![pw455,pw456,pw457,pw458]⟩

private def pw459 := cornerPower qLo qHi (33414595/33554432:ℚ) (9934027763820,9934027763824) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (8248771/33554432:ℚ) (1081897778183,1081897778202) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (11674173/33554432:ℚ) (1876104495085,1876104495110) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (30268867/33554432:ℚ) (8493115334211,8493115334223) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw454,pw15,![pw459,pw460,pw461,pw462]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw55.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011001110 : Fin 3 → ℚ := ![(38185/524288:ℚ), (25285/1048576:ℚ), (-7617103/8388608:ℚ)]

private def mixed_10011001110 : ℚ := (3391/32768:ℚ)

private def form_10011001110 : CornerBilinear := cornerBilinearOf 2 shift_10011001110 mixed_10011001110

private theorem check_10011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011001110) (cross:=mixed_10011001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011001110) (ps:=profiles) box_10011001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt102 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw303,pw280,pw100] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_10011001111 : RayRectangle := box_1001100111.half false true

private def box_100110011110 : RayRectangle := box_10011001111.half true false

private theorem check_100110011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011110 :=
  adaptiveCornerCheck_omitted (r:=box_100110011110) (main:=2) ![⟨(1974967839573,1974967839597),
    (5354505562457,5354505562521),
    (5634096291049,5634096291111)⟩,⟨(1458978784957,1458978784979),
    (5064145854069,5064145854135),
    (4761456152524,4761456152591)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100110011111 : RayRectangle := box_10011001111.half true true

private theorem check_100110011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110011111) (main:=2) ![(189927/1048576:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(27737/131072:ℚ), (17589/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001111 :=
  adaptiveCornerCheck_split box_10011001111 true check_100110011110 check_100110011111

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

private def pw463 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (7766375/8388608:ℚ) (8850113868918,8850113868928) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (3572071/8388608:ℚ) (2584304849052,2584304849079) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (4292249/8388608:ℚ) (3457546263838,3457546263866) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (8290663/8388608:ℚ) (9815573512435,9815573512439) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw463,pw7,![pw464,pw465,pw466,pw467]⟩

private def pw468 := cornerPower qLo qHi (4121813/4194304:ℚ) (9727455804097,9727455804102) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (1500373/4194304:ℚ) (1960543978986,1960543979010) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (1907499/4194304:ℚ) (2868354526691,2868354526718) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (3859669/4194304:ℚ) (8765309453463,8765309453474) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw463,pw139,![pw468,pw469,pw470,pw471]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw18.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110100 : Fin 3 → ℚ := ![(6863/131072:ℚ), (140401/2097152:ℚ), (-3742149/4194304:ℚ)]

private def mixed_100110100 : ℚ := (6821/131072:ℚ)

private def form_100110100 : CornerBilinear := cornerBilinearOf 2 shift_100110100 mixed_100110100

private theorem check_100110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110100) (cross:=mixed_100110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110100) (ps:=profiles) box_100110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt100 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw308,pw31,pw183] (by decide +kernel) (gx:=gap50Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_100110101 : RayRectangle := box_10011010.half false true

private def box_1001101010 : RayRectangle := box_100110101.half true false

private def pw472 := cornerPower qLo qHi (16007961/16777216:ℚ) (9283084788343,9283084788350) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (6570777/16777216:ℚ) (2263376202621,2263376202647) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (8109287/16777216:ℚ) (3159136115458,3159136115485) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw463,pw463,![pw472,pw473,pw474,pw472]⟩

private def pw475 := cornerPower qLo qHi (16517527/16777216:ℚ) (9755781935144,9755781935148) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (7080343/16777216:ℚ) (2547821954644,2547821954671) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (8648297/16777216:ℚ) (3498362033366,3498362033393) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (15468951/16777216:ℚ) (8792568414233,8792568414243) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw7,pw463,![pw475,pw476,pw477,pw478]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw308.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw308.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001101010 : Fin 3 → ℚ := ![(3039/65536:ℚ), (39487/524288:ℚ), (-3722999/4194304:ℚ)]

private def mixed_1001101010 : ℚ := (685/16384:ℚ)

private def form_1001101010 : CornerBilinear := cornerBilinearOf 2 shift_1001101010 mixed_1001101010

private theorem check_1001101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101010) (cross:=mixed_1001101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101010) (ps:=profiles) box_1001101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt109 pt64 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw271,pw101,pw92] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_1001101011 : RayRectangle := box_100110101.half true true

private def box_10011010110 : RayRectangle := box_1001101011.half false false

private def pw479 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (1016417/1048576:ℚ) (9518283548890,9518283548897) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (426593/1048576:ℚ) (2404005948504,2404005948530) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (523679/1048576:ℚ) (3327198574192,3327198574220) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (983649/1048576:ℚ) (9036532684441,9036532684450) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw479,pw463,![pw480,pw481,pw482,pw483]⟩

private def pw484 := cornerPower qLo qHi (8370555/8388608:ℚ) (9965911731535,9965911731538) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (3127675/8388608:ℚ) (2093600633366,2093600633391) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (3950213/8388608:ℚ) (3031149016016,3031149016043) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (7584123/8388608:ℚ) (8523209390824,8523209390836) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw479,pw139,![pw484,pw485,pw486,pw487]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw308.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw18.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010110 : Fin 3 → ℚ := ![(3351/65536:ℚ), (33055/524288:ℚ), (-3746015/4194304:ℚ)]

private def mixed_10011010110 : ℚ := (853/16384:ℚ)

private def form_10011010110 : CornerBilinear := cornerBilinearOf 2 shift_10011010110 mixed_10011010110

private theorem check_10011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010110) (cross:=mixed_10011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010110) (ps:=profiles) box_10011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt108 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw308,pw16,pw100] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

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

private def pw488 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (32467207/33554432:ℚ) (9491332157712,9491332157718) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (11495687/33554432:ℚ) (1830845647256,1830845647280) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (14718713/33554432:ℚ) (2708778750185,2708778750212) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (31418631/33554432:ℚ) (9010093468794,9010093468803) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw488,pw139,![pw489,pw490,pw491,pw492]⟩

private def pw493 := cornerPower qLo qHi (33436889/33554432:ℚ) (9944534815998,9944534816001) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (10368217/33554432:ℚ) (1554520708957,1554520708980) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (13749031/33554432:ℚ) (2431432494487,2431432494513) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (30291161/33554432:ℚ) (8503032130268,8503032130280) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw488,pw438,![pw493,pw494,pw495,pw496]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw18.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011011000 : Fin 3 → ℚ := ![(15799/262144:ℚ), (3015/65536:ℚ), (-15103113/16777216:ℚ)]

private def mixed_10011011000 : ℚ := (1179/16384:ℚ)

private def form_10011011000 : CornerBilinear := cornerBilinearOf 2 shift_10011011000 mixed_10011011000

private theorem check_10011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011011000) (cross:=mixed_10011011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011011000) (ps:=profiles) box_10011011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt104 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw149,pw271,pw100] (by decide +kernel) (gx:=gap55Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_10011011001 : RayRectangle := box_1001101100.half false true

private def box_100110110010 : RayRectangle := box_10011011001.half true false

private theorem check_100110110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110010 :=
  adaptiveCornerCheck_omitted (r:=box_100110110010) (main:=2) ![⟨(2546421912146,2546421912172),
    (5904169184603,5904169184663),
    (6165745954114,6165745954171)⟩,⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100110110011 : RayRectangle := box_10011011001.half true true

private theorem check_100110110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100110110011) (main:=2) ![(62031/262144:ℚ), (20383/131072:ℚ), (1:ℚ)] ![(283237/1048576:ℚ), (193339/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011001 :=
  adaptiveCornerCheck_split box_10011011001 true check_100110110010 check_100110110011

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

private def box_10011100000 : RayRectangle := box_1001110000.half false false

private def pw497 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (32416393/33554432:ℚ) (9467798700827,9467798700834) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (7250569/33554432:ℚ) (881863028390,881863028407) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (10575223/33554432:ℚ) (1603999164757,1603999164780) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (31367817/33554432:ℚ) (8987007990233,8987007990243) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw497,pw15,![pw498,pw499,pw500,pw501]⟩

private def pw502 := cornerPower qLo qHi (16712181/16777216:ℚ) (9938630398150,9938630398154) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (3080693/16777216:ℚ) (681324985413,681324985429) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (4783627/16777216:ℚ) (1368531299655,1368531299676) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (15139317/16777216:ℚ) (8497459356243,8497459356255) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw497,pw254,![pw502,pw503,pw504,pw505]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw42.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011100000 : Fin 3 → ℚ := ![(47825/524288:ℚ), (-6193/1048576:ℚ), (-7691443/8388608:ℚ)]

private def mixed_10011100000 : ℚ := (325/2048:ℚ)

private def form_10011100000 : CornerBilinear := cornerBilinearOf 2 shift_10011100000 mixed_10011100000

private theorem check_10011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100000) (cross:=mixed_10011100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100000) (ps:=profiles) box_10011100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt92 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw54,pw149,pw100] (by decide +kernel) (gx:=gap56Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_10011100001 : RayRectangle := box_1001110000.half false true

private def box_100111000010 : RayRectangle := box_10011100001.half true false

private theorem check_100111000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000010 :=
  adaptiveCornerCheck_omitted (r:=box_100111000010) (main:=2) ![⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100111000011 : RayRectangle := box_10011100001.half true true

private theorem check_100111000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_100111000011) (main:=2) ![(137767/1048576:ℚ), (72011/1048576:ℚ), (1:ℚ)] ![(166257/1048576:ℚ), (94519/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100001 :=
  adaptiveCornerCheck_split box_10011100001 true check_100111000010 check_100111000011

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_split box_1001110000 false check_10011100000 check_10011100001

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

private def pw506 := cornerPower qLo qHi (14030343/16777216:ℚ) (7532256725702,7532256725719) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (9836039/16777216:ℚ) (4289905689774,4289905689801) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (11135481/16777216:ℚ) (5222270645427,5222270645453) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (18224647/16777216:ℚ) (11401508896528,11401508896541) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw7,pw105,![pw506,pw507,pw508,pw509]⟩

private def pw510 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw105,pw0,![pw510,pw510,pw511,pw512]⟩

private def pw513 := cornerPower qLo qHi (16239523/16777216:ℚ) (9496818243162,9496818243169) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (12045219/16777216:ℚ) (5914467662461,5914467662485) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (13120605/16777216:ℚ) (6772980706193,6772980706214) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw105,pw105,![pw513,pw514,pw515,pw513]⟩

private def shift_101000 : Fin 3 → ℚ := ![(154655/1048576:ℚ), (-274241/4194304:ℚ), (-15852385/16777216:ℚ)]

private def mixed_101000 : ℚ := (70223/262144:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt117 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw162,pw67,pw68] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def box_10100100 : RayRectangle := box_1010010.half true false

private def pw516 := cornerPower qLo qHi (7553195/8388608:ℚ) (8468185662106,8468185662118) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (4407467/8388608:ℚ) (3605800245641,3605800245669) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (5029717/8388608:ℚ) (4445354141661,4445354141688) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (8601771/8388608:ℚ) (10405737919647,10405737919653) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw7,pw123,![pw516,pw517,pw518,pw519]⟩

private def pw520 := cornerPower qLo qHi (3802617/4194304:ℚ) (8560843261317,8560843261329) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (2754041/4194304:ℚ) (5133859607894,5133859607920) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (3013127/4194304:ℚ) (5920141341393,5920141341416) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (4326905/4194304:ℚ) (10505691898126,10505691898133) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw123,pw105,![pw520,pw521,pw522,pw523]⟩

private def pw524 := cornerPower qLo qHi (16132917/16777216:ℚ) (9398197089163,9398197089170) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (9841461/16777216:ℚ) (4293654349465,4293654349492) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (11130059/16777216:ℚ) (5218240998074,5218240998099) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw123,pw123,![pw524,pw525,pw526,pw524]⟩

private def shift_10100100 : Fin 3 → ℚ := ![(790039/1048576:ℚ), (-641863/1048576:ℚ), (-11063869/8388608:ℚ)]

private def mixed_10100100 : ℚ := (76799/65536:ℚ)

private def form_10100100 : CornerBilinear := cornerBilinearOf 2 shift_10100100 mixed_10100100

private theorem check_10100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100100) (cross:=mixed_10100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100100) (ps:=profiles) box_10100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt120 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw148,pw30,pw93] (by decide +kernel) (gx:=gap38Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10100101 : RayRectangle := box_1010010.half true true

private def box_101001010 : RayRectangle := box_10100101.half false false

private def pw527 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (976223/1048576:ℚ) (8928644325790,8928644325800) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (583007/1048576:ℚ) (3944133634784,3944133634812) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (662177/1048576:ℚ) (4826147144468,4826147144495) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (1041759/1048576:ℚ) (9897154560447,9897154560451) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw527,pw123,![pw528,pw529,pw530,pw531]⟩

private def pw532 := cornerPower qLo qHi (16555015/16777216:ℚ) (9790898855739,9790898855744) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (8166407/16777216:ℚ) (3194477681581,3194477681609) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (9659385/16777216:ℚ) (4168433487446,4168433487474) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (15506439/16777216:ℚ) (8826365073645,8826365073655) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw527,pw7,![pw532,pw533,pw534,pw535]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap58Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001010 : Fin 3 → ℚ := ![(20355/524288:ℚ), (12061/131072:ℚ), (-3686399/4194304:ℚ)]

private def mixed_101001010 : ℚ := (1849/65536:ℚ)

private def form_101001010 : CornerBilinear := cornerBilinearOf 2 shift_101001010 mixed_101001010

private theorem check_101001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001010) (cross:=mixed_101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001010) (ps:=profiles) box_101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt64 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw101,pw17,pw183] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_101001011 : RayRectangle := box_10100101.half false true

private def box_1010010110 : RayRectangle := box_101001011.half true false

private def pw536 := cornerPower qLo qHi (32171451/33554432:ℚ) (9354661688184,9354661688191) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (17491387/33554432:ℚ) (3561012232781,3561012232809) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (20257349/33554432:ℚ) (4493948361674,4493948361701) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw527,pw527,![pw536,pw537,pw538,pw536]⟩

private def pw539 := cornerPower qLo qHi (33196635/33554432:ℚ) (9831520448780,9831520448784) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (18516571/33554432:ℚ) (3897441443097,3897441443125) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (21329317/33554432:ℚ) (4876657606841,4876657606868) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (31099483/33554432:ℚ) (8865463223778,8865463223788) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw123,pw527,![pw539,pw540,pw541,pw542]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw101.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap60Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw101.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010010110 : Fin 3 → ℚ := ![(18509/524288:ℚ), (102635/1048576:ℚ), (-1835131/2097152:ℚ)]

private def mixed_1010010110 : ℚ := (757/32768:ℚ)

private def form_1010010110 : CornerBilinear := cornerBilinearOf 2 shift_1010010110 mixed_1010010110

private theorem check_1010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010110) (cross:=mixed_1010010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010110) (ps:=profiles) box_1010010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt125 pt122 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw161,pw148,pw92] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_1010010111 : RayRectangle := box_101001011.half true true

private def box_10100101110 : RayRectangle := box_1010010111.half false false

private def box_101001011100 : RayRectangle := box_10100101110.half true false

private def pw543 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (32639935/33554432:ℚ) (9571488654682,9571488654688) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (16911295/33554432:ℚ) (3375653896229,3375653896257) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (19788865/33554432:ℚ) (4330341283655,4330341283682) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (31591359/33554432:ℚ) (9088729395614,9088729395623) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw527,pw543,![pw544,pw545,pw546,pw547]⟩

private def pw548 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (32683985/33554432:ℚ) (9591970376773,9591970376779) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (18003921/33554432:ℚ) (3727806937966,3727806937993) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (20793391/33554432:ℚ) (4683880943643,4683880943670) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (31635409/33554432:ℚ) (9108823877607,9108823877616) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw548,pw527,![pw549,pw550,pw551,pw552]⟩

private def pw553 := cornerPower qLo qHi (8288005/8388608:ℚ) (9810586279438,9810586279442) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (4355845/8388608:ℚ) (3539092896009,3539092896037) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (5081339/8388608:ℚ) (4517883949896,4517883949923) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (7763717/8388608:ℚ) (8845313650568,8845313650578) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw548,pw543,![pw553,pw554,pw555,pw556]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (19/32:ℚ) pw101.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((19/32:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap62Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw31.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001011100 : Fin 3 → ℚ := ![(4959/131072:ℚ), (23861/262144:ℚ), (-14746811/16777216:ℚ)]

private def mixed_101001011100 : ℚ := (449/16384:ℚ)

private def form_101001011100 : CornerBilinear := cornerBilinearOf 2 shift_101001011100 mixed_101001011100

private theorem check_101001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001011100) (cross:=mixed_101001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001011100) (ps:=profiles) box_101001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt127 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw101,pw131,pw100] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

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

private def pw557 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (31449937/33554432:ℚ) (9024327081442,9024327081451) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (23061329/33554432:ℚ) (5519048299314,5519048299339) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (25173167/33554432:ℚ) (6341289863303,6341289863325) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (33547089/33554432:ℚ) (9996531714589,9996531714592) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw557,pw105,![pw558,pw559,pw560,pw561]⟩

private def pw562 := cornerPower qLo qHi (16646417/16777216:ℚ) (9876714779924,9876714779927) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (10354961/16777216:ℚ) (4654115370518,4654115370545) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (11665135/16777216:ℚ) (5621408780376,5621408780400) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (15597841/16777216:ℚ) (8908967343244,8908967343254) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw557,pw123,![pw562,pw563,pw564,pw565]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw131.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001100 : Fin 3 → ℚ := ![(31581/1048576:ℚ), (58061/524288:ℚ), (-7271579/8388608:ℚ)]

private def mixed_101001100 : ℚ := (2001/131072:ℚ)

private def form_101001100 : CornerBilinear := cornerBilinearOf 2 shift_101001100 mixed_101001100

private theorem check_101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001100) (cross:=mixed_101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001100) (ps:=profiles) box_101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt122 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw148,pw294,pw115] (by decide +kernel) (gx:=gap63Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_101001101 : RayRectangle := box_10100110.half false true

private def box_1010011010 : RayRectangle := box_101001101.half true false

private def pw566 := cornerPower qLo qHi (32368803/33554432:ℚ) (9445777932664,9445777932671) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (21883043/33554432:ℚ) (5078835067138,5078835067164) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (24254301/33554432:ℚ) (5978357708391,5978357708415) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw557,pw557,![pw566,pw567,pw568,pw566]⟩

private def pw569 := cornerPower qLo qHi (8349275/8388608:ℚ) (9925785327694,9925785327697) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (5727835/8388608:ℚ) (5462263697619,5462263697644) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (6330789/8388608:ℚ) (6401279151541,6401279151564) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (7824987/8388608:ℚ) (8956208305493,8956208305502) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw105,pw557,![pw569,pw570,pw571,pw572]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw148.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap65Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw148.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011010 : Fin 3 → ℚ := ![(29211/1048576:ℚ), (60389/524288:ℚ), (-7243049/8388608:ℚ)]

private def mixed_1010011010 : ℚ := (203/16384:ℚ)

private def form_1010011010 : CornerBilinear := cornerBilinearOf 2 shift_1010011010 mixed_1010011010

private theorem check_1010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011010) (cross:=mixed_1010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011010) (ps:=profiles) box_1010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt132 pt119 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw30,pw43,pw92] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_1010011011 : RayRectangle := box_101001101.half true true

private def box_10100110110 : RayRectangle := box_1010011011.half false false

private def box_101001101100 : RayRectangle := box_10100110110.half true false

private def pw573 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (2051885/2097152:ℚ) (9660052374847,9660052374852) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (1330989/2097152:ℚ) (4864525986633,4864525986660) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (1487059/2097152:ℚ) (5799123926556,5799123926580) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (1986349/2097152:ℚ) (9175622437428,9175622437436) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw557,pw573,![pw574,pw575,pw576,pw577]⟩

private def pw578 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (32882931/33554432:ℚ) (9684674462895,9684674462900) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (22397171/33554432:ℚ) (5269254472978,5269254473004) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (24788749/33554432:ℚ) (6188493080446,6188493080469) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (31834355/33554432:ℚ) (9199781780688,9199781780696) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw578,pw557,![pw579,pw580,pw581,pw582]⟩

private def pw583 := cornerPower qLo qHi (33344039/33554432:ℚ) (9900802094656,9900802094659) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (21809703/33554432:ℚ) (5051883118229,5051883118255) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (24327641/33554432:ℚ) (6007034911510,6007034911534) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (31246887/33554432:ℚ) (8932155842603,8932155842613) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw578,pw573,![pw583,pw584,pw585,pw586]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (23/32:ℚ) pw148.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((23/32:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap67Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw17.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001101100 : Fin 3 → ℚ := ![(7819/262144:ℚ), (57453/524288:ℚ), (-14551141/16777216:ℚ)]

private def mixed_101001101100 : ℚ := (249/16384:ℚ)

private def form_101001101100 : CornerBilinear := cornerBilinearOf 2 shift_101001101100 mixed_101001101100

private theorem check_101001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001101100) (cross:=mixed_101001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001101100) (ps:=profiles) box_101001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw148,pw113,pw100] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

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

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def box_10100111000 : RayRectangle := box_1010011100.half false false

private def box_101001110000 : RayRectangle := box_10100111000.half true false

private def pw587 := cornerPower qLo qHi (32730511/33554432:ℚ) (9613620894177,9613620894182) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (19099023/33554432:ℚ) (4093532802206,4093532802234) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (21795441/33554432:ℚ) (5046648079648,5046648079674) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (31681935/33554432:ℚ) (9130065627595,9130065627603) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw123,pw548,![pw587,pw588,pw589,pw590]⟩

private def pw591 := cornerPower qLo qHi (32779299/33554432:ℚ) (9636343360730,9636343360735) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (20196387/33554432:ℚ) (4472532227566,4472532227593) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (22795229/33554432:ℚ) (5418454039243,5418454039269) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (31730723/33554432:ℚ) (9152359716482,9152359716490) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw573,pw123,![pw591,pw592,pw593,pw594]⟩

private def pw595 := cornerPower qLo qHi (4155455/4194304:ℚ) (9853593860231,9853593860235) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (2451519/4194304:ℚ) (4269211686703,4269211686731) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (2791361/4194304:ℚ) (5244559934058,5244559934084) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (3893311/4194304:ℚ) (8886710497699,8886710497709) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw573,pw548,![pw595,pw596,pw597,pw598]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (21/32:ℚ) pw131.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((21/32:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap69Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw161.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001110000 : Fin 3 → ℚ := ![(17543/524288:ℚ), (52891/524288:ℚ), (-7323629/8388608:ℚ)]

private def mixed_101001110000 : ℚ := (21/1024:ℚ)

private def form_101001110000 : CornerBilinear := cornerBilinearOf 2 shift_101001110000 mixed_101001110000

private theorem check_101001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110000) (cross:=mixed_101001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110000) (ps:=profiles) box_101001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt137 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw131,pw148,pw100] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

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

private def box_1010011101 : RayRectangle := box_101001110.half true true

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010011101) (main:=2) ![(494319/1048576:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(18105/32768:ℚ), (421659/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw599 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (30657109/33554432:ℚ) (8666422173399,8666422173410) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (26462805/33554432:ℚ) (6863855829315,6863855829335) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (28063147/33554432:ℚ) (7533303778484,7533303778501) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (34851413/33554432:ℚ) (10619525774669,10619525774676) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw105,pw599,![pw600,pw601,pw602,pw603]⟩

private def pw604 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw599,pw0,![pw604,pw604,pw605,pw606]⟩

private def pw607 := cornerPower qLo qHi (16358731/16777216:ℚ) (9607546824329,9607546824334) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (14261579/16777216:ℚ) (7729960516203,7729960516220) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (15098549/16777216:ℚ) (8461220131855,8461220131867) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw599,pw599,![pw607,pw608,pw609,pw607]⟩

private def gap70Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw113.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap71Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw162.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101000 : Fin 3 → ℚ := ![(40915/2097152:ℚ), (72423/524288:ℚ), (-14169995/16777216:ℚ)]

private def mixed_10101000 : ℚ := (147/65536:ℚ)

private def form_10101000 : CornerBilinear := cornerBilinearOf 2 shift_10101000 mixed_10101000

private theorem check_10101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101000) (cross:=mixed_10101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101000) (ps:=profiles) box_10101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt140 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw88,pw100,pw89] (by decide +kernel) (gx:=gap70Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def box_101010010 : RayRectangle := box_10101001.half false false

private def pw610 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (31687275/33554432:ℚ) (9132504807637,9132504807646) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (27492971/33554432:ℚ) (7292157157332,7292157157351) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (29130133/33554432:ℚ) (7992295551582,7992295551597) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (33784427/33554432:ℚ) (10108857026120,10108857026124) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw610,pw599,![pw611,pw612,pw613,pw614]⟩

private def pw615 := cornerPower qLo qHi (33508253/33554432:ℚ) (9978195871078,9978195871081) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (25119645/33554432:ℚ) (6319933817685,6319933817708) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (27309155/33554432:ℚ) (7215033829354,7215033829373) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (31411101/33554432:ℚ) (9006671109820,9006671109829) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw610,pw105,![pw615,pw616,pw617,pw618]⟩

private def gap72Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw113.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap73Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw113.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010010 : Fin 3 → ℚ := ![(25123/1048576:ℚ), (263707/2097152:ℚ), (-897001/1048576:ℚ)]

private def mixed_101010010 : ℚ := (959/131072:ℚ)

private def form_101010010 : CornerBilinear := cornerBilinearOf 2 shift_101010010 mixed_101010010

private theorem check_101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010010) (cross:=mixed_101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010010) (ps:=profiles) box_101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt119 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw53,pw162,pw115] (by decide +kernel) (gx:=gap72Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private def box_101010011 : RayRectangle := box_10101001.half false true

private def box_1010100110 : RayRectangle := box_101010011.half true false

private def box_10101001100 : RayRectangle := box_1010100110.half false false

private def pw619 := cornerPower qLo qHi (32595539/33554432:ℚ) (9550862408468,9550862408473) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (26304083/33554432:ℚ) (6798719209657,6798719209677) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (28221869/33554432:ℚ) (7600946722681,7600946722698) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw610,pw610,![pw619,pw620,pw621,pw619]⟩

private def pw622 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (16101183/16777216:ℚ) (9368913422188,9368913422195) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (14004031/16777216:ℚ) (7509880268044,7509880268061) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (14831809/16777216:ℚ) (8225525609355,8225525609369) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (16625471/16777216:ℚ) (9857024497539,9857024497543) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw622,pw599,![pw623,pw624,pw625,pw626]⟩

private def pw627 := cornerPower qLo qHi (33110443/33554432:ℚ) (9791092423764,9791092423768) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (26818987/33554432:ℚ) (7010858903704,7010858903723) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (28755541/33554432:ℚ) (7830014756780,7830014756795) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (32061867/33554432:ℚ) (9304208282720,9304208282728) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw622,pw610,![pw627,pw628,pw629,pw630]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw43.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap75Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw43.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101001100 : Fin 3 → ℚ := ![(11815/524288:ℚ), (67725/524288:ℚ), (-14301457/16777216:ℚ)]

private def mixed_10101001100 : ℚ := (187/32768:ℚ)

private def form_10101001100 : CornerBilinear := cornerBilinearOf 2 shift_10101001100 mixed_10101001100

private theorem check_10101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101001100) (cross:=mixed_10101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101001100) (ps:=profiles) box_10101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt145 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw53,pw67,pw183] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_10101001101 : RayRectangle := box_1010100110.half false true

private def box_101010011010 : RayRectangle := box_10101001101.half true false

private def pw631 := cornerPower qLo qHi (16327933/16777216:ℚ) (9578894151881,9578894151887) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (13706493/16777216:ℚ) (7258560812240,7258560812259) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (14605059/16777216:ℚ) (8027105639002,8027105639017) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw622,pw622,![pw631,pw632,pw633,pw631]⟩

private def pw634 := cornerPower qLo qHi (33170881/33554432:ℚ) (9819434194140,9819434194145) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (27928001/33554432:ℚ) (7475884366329,7475884366347) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (29743679/33554432:ℚ) (8260740156536,8260740156550) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (32122305/33554432:ℚ) (9332021998152,9332021998159) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw599,pw622,![pw634,pw635,pw636,pw637]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (7/8:ℚ) pw53.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap77Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw53.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010011010 : Fin 3 → ℚ := ![(2865/131072:ℚ), (68601/524288:ℚ), (-7138397/8388608:ℚ)]

private def mixed_101010011010 : ℚ := (81/16384:ℚ)

private def form_101010011010 : CornerBilinear := cornerBilinearOf 2 shift_101010011010 mixed_101010011010

private theorem check_101010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010011010) (cross:=mixed_101010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010011010) (ps:=profiles) box_101010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt148 pt142 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw162,pw67,pw92] (by decide +kernel) (gx:=gap76Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_101010011011 : RayRectangle := box_10101001101.half true true

private def box_1010100110110 : RayRectangle := box_101010011011.half false false

private def pw638 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (32913373/33554432:ℚ) (9698888722469,9698888722474) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (27670493/33554432:ℚ) (7366926610303,7366926610321) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (29476899/33554432:ℚ) (8143613887493,8143613887508) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (32389085/33554432:ℚ) (9455160472974,9455160472981) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw638,pw622,![pw639,pw640,pw641,pw642]⟩

private def pw643 := cornerPower qLo qHi (8341975/8388608:ℚ) (9912033928902,9912033928906) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (6769111/8388608:ℚ) (7117830537904,7117830537923) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (7255593/8388608:ℚ) (7945485482583,7945485482599) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (7948759/8388608:ℚ) (9181778735002,9181778735010) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw638,pw610,![pw643,pw644,pw645,pw646]⟩

private def gap78Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (55/64:ℚ) pw53.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap79Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw43.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100110110 : Fin 3 → ℚ := ![(5987/262144:ℚ), (67011/524288:ℚ), (-14319751/16777216:ℚ)]

private def mixed_1010100110110 : ℚ := (25/4096:ℚ)

private def form_1010100110110 : CornerBilinear := cornerBilinearOf 2 shift_1010100110110 mixed_1010100110110

private theorem check_1010100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100110110) (cross:=mixed_1010100110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100110110) (ps:=profiles) box_1010100110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt147 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw53,pw67,pw92] (by decide +kernel) (gx:=gap78Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel) hx hy)

private def box_1010100110111 : RayRectangle := box_101010011011.half false true

private theorem check_1010100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010100110111) (main:=2) ![(205699/262144:ℚ), (188043/262144:ℚ), (1:ℚ)] ![(424375/524288:ℚ), (801257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011011 :=
  adaptiveCornerCheck_split box_101010011011 false check_1010100110110 check_1010100110111

private theorem check_10101001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001101 :=
  adaptiveCornerCheck_split box_10101001101 true check_101010011010 check_101010011011

private theorem check_1010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110 :=
  adaptiveCornerCheck_split box_1010100110 false check_10101001100 check_10101001101

private def box_1010100111 : RayRectangle := box_101010011.half true true

private def box_10101001110 : RayRectangle := box_1010100111.half false false

private def box_101010011100 : RayRectangle := box_10101001110.half true false

private def box_1010100111000 : RayRectangle := box_101010011100.half false false

private def pw647 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (33051331/33554432:ℚ) (9763401725032,9763401725037) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (25711299/33554432:ℚ) (6557485328494,6557485328515) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (27766077/33554432:ℚ) (7407301559794,7407301559812) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (32002755/33554432:ℚ) (9277034446890,9277034446897) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw610,pw647,![pw648,pw649,pw650,pw651]⟩

private def pw652 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (32852989/33554432:ℚ) (9670701174873,9670701174878) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (26561533/33554432:ℚ) (6904487530400,6904487530420) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (28488707/33554432:ℚ) (7715167830920,7715167830936) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (32328701/33554432:ℚ) (9427236696293,9427236696300) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw652,pw610,![pw653,pw654,pw655,pw656]⟩

private def pw657 := cornerPower qLo qHi (2081795/2097152:ℚ) (9884185387067,9884185387071) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (1623043/2097152:ℚ) (6661834803552,6661834803573) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (1752061/2097152:ℚ) (7520470985152,7520470985169) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (1983491/2097152:ℚ) (9154706450755,9154706450764) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw652,pw647,![pw657,pw658,pw659,pw660]⟩

private def gap80Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (53/64:ℚ) pw43.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((53/64:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap81Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw294.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw294 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100111000 : Fin 3 → ℚ := ![(785/32768:ℚ), (16331/131072:ℚ), (-14363987/16777216:ℚ)]

private def mixed_1010100111000 : ℚ := (61/8192:ℚ)

private def form_1010100111000 : CornerBilinear := cornerBilinearOf 2 shift_1010100111000 mixed_1010100111000

private theorem check_1010100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100111000) (cross:=mixed_1010100111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100111000) (ps:=profiles) box_1010100111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt152 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw43,pw162,pw92] (by decide +kernel) (gx:=gap80Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_1010100111001 : RayRectangle := box_101010011100.half false true

private theorem check_1010100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010100111001) (main:=2) ![(775449/1048576:ℚ), (706421/1048576:ℚ), (1:ℚ)] ![(801257/1048576:ℚ), (188695/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011100 :=
  adaptiveCornerCheck_split box_101010011100 false check_1010100111000 check_1010100111001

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

private def pw661 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (15906873/16777216:ℚ) (9190343885844,9190343885852) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (14858297/16777216:ℚ) (8248820701253,8248820701267) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (15550407/16777216:ℚ) (8866064606223,8866064606234) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (16955449/16777216:ℚ) (10168901140246,10168901140250) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw599,pw661,![pw662,pw663,pw664,pw665]⟩

private def pw666 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw661,pw0,![pw666,pw666,pw667,pw668]⟩

private def pw669 := cornerPower qLo qHi (32844151/33554432:ℚ) (9666578093649,9666578093655) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (30746999/33554432:ℚ) (8706732020439,8706732020450) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (32167561/33554432:ℚ) (9352868975587,9352868975594) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw661,pw661,![pw669,pw670,pw671,pw669]⟩

private def gap82Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw162.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap83Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw88.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101000 : Fin 3 → ℚ := ![(9573/524288:ℚ), (74019/524288:ℚ), (-7059465/8388608:ℚ)]

private def mixed_1010101000 : ℚ := (65/65536:ℚ)

private def form_1010101000 : CornerBilinear := cornerBilinearOf 2 shift_1010101000 mixed_1010101000

private theorem check_1010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101000) (cross:=mixed_1010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101000) (ps:=profiles) box_1010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt155 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw100,pw92,pw115] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_1010101001 : RayRectangle := box_101010100.half true true

private def box_10101010010 : RayRectangle := box_1010101001.half false false

private def pw672 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (8082237/8388608:ℚ) (9427350856060,9427350856067) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (7557949/8388608:ℚ) (8476634904655,8476634904667) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (7908547/8388608:ℚ) (9108266667989,9108266667998) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (8344381/8388608:ℚ) (9916565461867,9916565461870) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw672,pw661,![pw673,pw674,pw675,pw676]⟩

private def pw677 := cornerPower qLo qHi (16616281/16777216:ℚ) (9848390018173,9848390018177) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (14519129/16777216:ℚ) (7952379789317,7952379789332) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (15365287/16777216:ℚ) (8699361316825,8699361316836) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (16091993/16777216:ℚ) (9360439325198,9360439325205) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw672,pw599,![pw677,pw678,pw679,pw680]⟩

private def gap84Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw162.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap85Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw162.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010010 : Fin 3 → ℚ := ![(1327/65536:ℚ), (35501/262144:ℚ), (-7104727/8388608:ℚ)]

private def mixed_10101010010 : ℚ := (51/16384:ℚ)

private def form_10101010010 : CornerBilinear := cornerBilinearOf 2 shift_10101010010 mixed_10101010010

private theorem check_10101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010010) (cross:=mixed_10101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010010) (ps:=profiles) box_10101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt142 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw67,pw100,pw183] (by decide +kernel) (gx:=gap84Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_10101010011 : RayRectangle := box_1010101001.half false true

private def box_101010100110 : RayRectangle := box_10101010011.half true false

private def pw681 := cornerPower qLo qHi (32780247/33554432:ℚ) (9636785077214,9636785077220) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (29634519/33554432:ℚ) (8212740278971,8212740278985) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (31182889/33554432:ℚ) (8903177428391,8903177428401) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw672,pw672,![pw681,pw682,pw683,pw681]⟩

private def pw684 := cornerPower qLo qHi (16647705/16777216:ℚ) (9877926037273,9877926037277) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (15074841/16777216:ℚ) (8440172068199,8440172068211) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (15858151/16777216:ℚ) (9145767829625,9145767829634) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (16123417/16777216:ℚ) (9389427092368,9389427092375) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw661,pw672,![pw684,pw685,pw686,pw687]⟩

private def gap86Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw67.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap87Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw67.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100110 : Fin 3 → ℚ := ![(10285/524288:ℚ), (71829/524288:ℚ), (-14184615/16777216:ℚ)]

private def mixed_101010100110 : ℚ := (5/2048:ℚ)

private def form_101010100110 : CornerBilinear := cornerBilinearOf 2 shift_101010100110 mixed_101010100110

private theorem check_101010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100110) (cross:=mixed_101010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100110) (ps:=profiles) box_101010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt160 pt157 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw88,pw100,pw92] (by decide +kernel) (gx:=gap86Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_101010100111 : RayRectangle := box_10101010011.half true true

private def box_1010101001110 : RayRectangle := box_101010100111.half false false

private def pw688 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (8259457/8388608:ℚ) (9757080379005,9757080379010) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (7473025/8388608:ℚ) (8326169350118,8326169350131) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (7862399/8388608:ℚ) (9024171997425,9024171997434) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (8128385/8388608:ℚ) (9512809119879,9512809119885) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw688,pw672,![pw689,pw690,pw691,pw692]⟩

private def pw693 := cornerPower qLo qHi (16745057/16777216:ℚ) (9969636067492,9969636067495) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (14647905/16777216:ℚ) (8064461372365,8064461372379) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (15498655/16777216:ℚ) (8819343606668,8819343606678) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (15958625/16777216:ℚ) (9237779656131,9237779656139) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw688,pw599,![pw693,pw694,pw695,pw696]⟩

private def gap88Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw67.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap89Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw162.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101001110 : Fin 3 → ℚ := ![(1351/65536:ℚ), (70291/524288:ℚ), (-7114623/8388608:ℚ)]

private def mixed_1010101001110 : ℚ := (29/8192:ℚ)

private def form_1010101001110 : CornerBilinear := cornerBilinearOf 2 shift_1010101001110 mixed_1010101001110

private theorem check_1010101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101001110) (cross:=mixed_1010101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101001110) (ps:=profiles) box_1010101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt159 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw67,pw88,pw92] (by decide +kernel) (gx:=gap88Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_1010101001111 : RayRectangle := box_101010100111.half false true

private theorem check_1010101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101001111) (main:=2) ![(28769/32768:ℚ), (423431/524288:ℚ), (1:ℚ)] ![(29585/32768:ℚ), (448621/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def pw697 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw697,pw0,![pw698,pw698,pw699,pw700]⟩

private def pw701 := cornerPower qLo qHi (33359355/33554432:ℚ) (9908011091936,9908011091940) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (31262203/33554432:ℚ) (8939096108941,8939096108951) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (32700933/33554432:ℚ) (9599854912586,9599854912591) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (32310779/33554432:ℚ) (9418954773211,9418954773218) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw697,pw661,![pw701,pw702,pw703,pw704]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw88.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010100 : Fin 3 → ℚ := ![(2391/131072:ℚ), (148053/1048576:ℚ), (-3529665/4194304:ℚ)]

private def mixed_10101010100 : ℚ := (1/1024:ℚ)

private def form_10101010100 : CornerBilinear := cornerBilinearOf 2 shift_10101010100 mixed_10101010100

private theorem check_10101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010100) (cross:=mixed_10101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010100) (ps:=profiles) box_10101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt156 pt157 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw100,pw183,pw183] (by decide +kernel) (gx:=gap90Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def box_101010101010 : RayRectangle := box_10101010101.half true false

private def pw705 := cornerPower qLo qHi (8227277/8388608:ℚ) (9696896805866,9696896805871) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (7965133/8388608:ℚ) (9211774695823,9211774695831) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (8287795/8388608:ℚ) (9810192294132,9810192294136) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw697,pw697,![pw705,pw706,pw707,pw705]⟩

private def pw708 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw708,pw708,pw709,pw708]⟩

private def pw710 := cornerPower qLo qHi (2089021/2097152:ℚ) (9938618144777,9938618144781) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (2023485/2097152:ℚ) (9448995883362,9448995883368) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (2105283/2097152:ℚ) (10061521227190,10061521227194) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw0,pw697,![pw710,pw711,pw712,pw711]⟩

private def gap91Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw100.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap92Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw100.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010101010 : Fin 3 → ℚ := ![(9277/524288:ℚ), (74787/524288:ℚ), (-14094355/16777216:ℚ)]

private def mixed_101010101010 : ℚ := (7/16384:ℚ)

private def form_101010101010 : CornerBilinear := cornerBilinearOf 2 shift_101010101010 mixed_101010101010

private theorem check_101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101010) (cross:=mixed_101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101010) (ps:=profiles) box_101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt166 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw92,pw183,pw92] (by decide +kernel) (gx:=gap91Cap) (gy:=gap92Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) hp (by decide +kernel) hx hy)

private def box_101010101011 : RayRectangle := box_10101010101.half true true

private def box_1010101010110 : RayRectangle := box_101010101011.half false false

private def box_10101010101100 : RayRectangle := box_1010101010110.half true false

private def pw713 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (33134111/33554432:ℚ) (9802187683949,9802187683953) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (31561247/33554432:ℚ) (9075002499406,9075002499415) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (32926177/33554432:ℚ) (9704869582670,9704869582675) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (32609823/33554432:ℚ) (9557496919364,9557496919370) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw697,pw713,![pw714,pw715,pw716,pw717]⟩

private def pw718 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (16583361/16777216:ℚ) (9817482905830,9817482905835) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (16059073/16777216:ℚ) (9330107034577,9330107034584) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (16708927/16777216:ℚ) (9935563458601,9935563458605) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (16321217/16777216:ℚ) (9572650170628,9572650170634) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw718,pw697,![pw719,pw720,pw721,pw722]⟩

private def pw723 := cornerPower qLo qHi (4173965/4194304:ℚ) (9923251150810,9923251150814) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (3977357/4194304:ℚ) (9192683677815,9192683677823) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (4149107/4194304:ℚ) (9829746634910,9829746634914) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (4042893/4194304:ℚ) (9433912895710,9433912895716) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw718,pw713,![pw723,pw724,pw725,pw726]⟩

private def gap93Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw100.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw727 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap94Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-61/64:ℚ) pw727.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw727 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010101100 : Fin 3 → ℚ := ![(605/32768:ℚ), (36831/262144:ℚ), (-7064615/8388608:ℚ)]

private def mixed_10101010101100 : ℚ := (5/4096:ℚ)

private def form_10101010101100 : CornerBilinear := cornerBilinearOf 2 shift_10101010101100 mixed_10101010101100

private theorem check_10101010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010101100) (cross:=mixed_10101010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010101100) (ps:=profiles) box_10101010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt166 pt169 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw100,pw92,pw92] (by decide +kernel) (gx:=gap93Cap) (gy:=gap94Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) hp (by decide +kernel) hx hy)

private def box_10101010101101 : RayRectangle := box_1010101010110.half true true

private theorem check_10101010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101010101101) (main:=2) ![(31145/32768:ℚ), (945701/1048576:ℚ), (1:ℚ)] ![(511377/524288:ℚ), (60739/65536:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010110 :=
  adaptiveCornerCheck_split box_1010101010110 true check_10101010101100 check_10101010101101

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

private def box_10101010110000 : RayRectangle := box_1010101011000.half true false

private def pw728 := cornerPower qLo qHi (4133707/4194304:ℚ) (9771982877057,9771982877062) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (3806027/4194304:ℚ) (8573014119717,8573014119729) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (3992757/4194304:ℚ) (9249161603280,9249161603288) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (4068171/4194304:ℚ) (9527572886669,9527572886675) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw661,pw688,![pw728,pw729,pw730,pw731]⟩

private def pw732 := cornerPower qLo qHi (33101753/33554432:ℚ) (9787019825363,9787019825367) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (31004601/33554432:ℚ) (8822631730932,8822631730942) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (32434247/33554432:ℚ) (9476064955825,9476064955831) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (32577465/33554432:ℚ) (9542469987761,9542469987767) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw713,pw661,![pw732,pw733,pw734,pw735]⟩

private def pw736 := cornerPower qLo qHi (33327249/33554432:ℚ) (9892901534360,9892901534364) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (30705809/33554432:ℚ) (8688252402113,8688252402124) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (32208751/33554432:ℚ) (9371857888036,9371857888043) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (32278673/33554432:ℚ) (9404125009818,9404125009825) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw713,pw688,![pw736,pw737,pw738,pw739]⟩

private def gap95Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw88.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw740 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap96Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw740.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw740 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010110000 : Fin 3 → ℚ := ![(2541/131072:ℚ), (36099/262144:ℚ), (-14173515/16777216:ℚ)]

private def mixed_10101010110000 : ℚ := (9/4096:ℚ)

private def form_10101010110000 : CornerBilinear := cornerBilinearOf 2 shift_10101010110000 mixed_10101010110000

private theorem check_10101010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010110000) (cross:=mixed_10101010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010110000) (ps:=profiles) box_10101010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt157 pt172 pt173 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw88,pw100,pw92] (by decide +kernel) (gx:=gap95Cap) (gy:=gap96Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) hp (by decide +kernel) hx hy)

private def box_10101010110001 : RayRectangle := box_1010101011000.half true true

private theorem check_10101010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_10101010110001) (main:=2) ![(945701/1048576:ℚ), (447885/524288:ℚ), (1:ℚ)] ![(60739/65536:ℚ), (460929/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1010101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011000 :=
  adaptiveCornerCheck_split box_1010101011000 true check_10101010110000 check_10101010110001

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

private def box_1010101100000 : RayRectangle := box_101010110000.half false false

private def pw741 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (32975011/33554432:ℚ) (9727692859522,9727692859527) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (28780707/33554432:ℚ) (7840878646807,7840878646823) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (30463837/33554432:ℚ) (8579986236755,8579986236767) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (32450723/33554432:ℚ) (9483695570091,9483695570097) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw741,pw599,![pw742,pw743,pw744,pw745]⟩

private def pw746 := cornerPower qLo qHi (4178549/4194304:ℚ) (9940529738377,9940529738380) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (3523189/4194304:ℚ) (7585432670411,7585432670428) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (3751307/4194304:ℚ) (8378481245816,8378481245829) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (3981941/4194304:ℚ) (9209481682250,9209481682258) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw741,pw622,![pw746,pw747,pw748,pw749]⟩

private def gap97Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (57/64:ℚ) pw162.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw162 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100000 : Fin 3 → ℚ := ![(5659/262144:ℚ), (68741/524288:ℚ), (-7136409/8388608:ℚ)]

private def mixed_1010101100000 : ℚ := (19/4096:ℚ)

private def form_1010101100000 : CornerBilinear := cornerBilinearOf 2 shift_1010101100000 mixed_1010101100000

private theorem check_1010101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100000) (cross:=mixed_1010101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100000) (ps:=profiles) box_1010101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt149 pt175 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw162,pw88,pw92] (by decide +kernel) (gx:=gap97Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_1010101100001 : RayRectangle := box_101010110000.half false true

private theorem check_1010101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1010101100001) (main:=2) ![(871187/1048576:ℚ), (798991/1048576:ℚ), (1:ℚ)] ![(448621/524288:ℚ), (424375/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110000 :=
  adaptiveCornerCheck_split box_101010110000 false check_1010101100000 check_1010101100001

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

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def box_10101100000 : RayRectangle := box_1010110000.half false false

private def box_101011000000 : RayRectangle := box_10101100000.half true false

private def pw750 := cornerPower qLo qHi (16468733/16777216:ℚ) (9710143901829,9710143901834) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (11750141/16777216:ℚ) (5686473819749,5686473819773) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (12891395/16777216:ℚ) (6586407878729,6586407878751) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (15944445/16777216:ℚ) (9224773335464,9224773335472) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw105,pw578,![pw750,pw751,pw752,pw753]⟩

private def pw754 := cornerPower qLo qHi (16496819/16777216:ℚ) (9736403669668,9736403669673) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (12302515/16777216:ℚ) (6115956019346,6115956019370) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (13387597/16777216:ℚ) (6992722756498,6992722756518) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (15972531/16777216:ℚ) (9250541223091,9250541223099) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw647,pw105,![pw754,pw755,pw756,pw757]⟩

private def pw758 := cornerPower qLo qHi (33451879/33554432:ℚ) (9951601833575,9951601833579) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (24014695/33554432:ℚ) (5885021227200,5885021227224) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (26316953/33554432:ℚ) (6803992280645,6803992280666) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (31354727/33554432:ℚ) (8981064569754,8981064569763) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw647,pw578,![pw758,pw759,pw760,pw761]⟩

private def gap98Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw113.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap99Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw30.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000000 : Fin 3 → ℚ := ![(1749/65536:ℚ), (15393/131072:ℚ), (-7228403/8388608:ℚ)]

private def mixed_101011000000 : ℚ := (179/16384:ℚ)

private def form_101011000000 : CornerBilinear := cornerBilinearOf 2 shift_101011000000 mixed_101011000000

private theorem check_101011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000000) (cross:=mixed_101011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000000) (ps:=profiles) box_101011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt177 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw113,pw43,pw100] (by decide +kernel) (gx:=gap98Cap) (gy:=gap99Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) hp (by decide +kernel) hx hy)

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

private def box_101100000 : RayRectangle := box_10110000.half false false

private def box_1011000000 : RayRectangle := box_101100000.half true false

private def box_10110000000 : RayRectangle := box_1011000000.half false false

private def box_101100000000 : RayRectangle := box_10110000000.half true false

private def pw762 := cornerPower qLo qHi (32560299/33554432:ℚ) (9534501706165,9534501706171) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (14734507/33554432:ℚ) (2713387159896,2713387159923) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (17771349/33554432:ℚ) (3651771543433,3651771543461) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (31511723/33554432:ℚ) (9052443080961,9052443080970) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw7,pw479,![pw762,pw763,pw764,pw765]⟩

private def pw766 := cornerPower qLo qHi (16299305/16777216:ℚ) (9552288656955,9552288656961) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (7910697/16777216:ℚ) (3037397196624,3037397196652) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (9390807/16777216:ℚ) (3986231674262,3986231674289) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (15775017/16777216:ℚ) (9069892883207,9069892883216) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw543,pw7,![pw766,pw767,pw768,pw769]⟩

private def pw770 := cornerPower qLo qHi (4133867/4194304:ℚ) (9772582373897,9772582373901) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (1905643/4194304:ℚ) (2863932291406,2863932291433) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (2288661/4194304:ℚ) (3828516692025,3828516692052) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (3871723/4194304:ℚ) (8808736842483,8808736842493) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw543,pw479,![pw770,pw771,pw772,pw773]⟩

private def gap100Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (17/32:ℚ) pw16.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap101Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-15/32:ℚ) pw271.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw271 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100000000 : Fin 3 → ℚ := ![(11333/262144:ℚ), (41745/524288:ℚ), (-3712759/4194304:ℚ)]

private def mixed_101100000000 : ℚ := (601/16384:ℚ)

private def form_101100000000 : CornerBilinear := cornerBilinearOf 2 shift_101100000000 mixed_101100000000

private theorem check_101100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000000) (cross:=mixed_101100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000000) (ps:=profiles) box_101100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt180 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw16,pw101,pw100] (by decide +kernel) (gx:=gap100Cap) (gy:=gap101Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) hp (by decide +kernel) hx hy)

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

private def box_1011000001 : RayRectangle := box_101100000.half true true

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1011000001) (main:=2) ![(345901/1048576:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(421659/1048576:ℚ), (283237/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_101100001) (main:=2) ![(208817/524288:ℚ), (109149/524288:ℚ), (1:ℚ)] ![(15569/32768:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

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

private def box_110000000000000 : RayRectangle := box_11000000000000.half false false

private def box_1100000000000000 : RayRectangle := box_110000000000000.half true false

private def pw774 := cornerPower qLo qHi (4130915/4194304:ℚ) (9761523842408,9761523842412) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (96157/4194304:ℚ) (25186642214,25186642218) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (63389/4194304:ℚ) (13012009044,13012009047) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (4098147/4194304:ℚ) (9639081843795,9639081843801) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw3,pw208,![pw774,pw775,pw776,pw777]⟩

private def pw778 := cornerPower qLo qHi (33066717/33554432:ℚ) (9770606427475,9770606427479) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (487715/33554432:ℚ) (12232032284,12232032287) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (749859/33554432:ℚ) (24187501190,24187501194) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (32804573/33554432:ℚ) (9648122227105,9648122227111) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw208,pw3,![pw778,pw779,pw780,pw781]⟩

private def pw782 := cornerPower qLo qHi (4160465/4194304:ℚ) (9872429738869,9872429738873) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (66607/4194304:ℚ) (14074420325,14074420328) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (4094929/4194304:ℚ) (9627088137715,9627088137721) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw208,pw208,![pw782,pw783,pw783,pw784]⟩

private def gap102Cap : ℚ := 4*(pw233.cert.values.hi)

private theorem gap102 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap102Cap:ℝ) :=
  momentBlendGap_rational_uniform pw233 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000000 : Fin 3 → ℚ := ![(-2221/131072:ℚ), (2147/16384:ℚ), (-1009763/1048576:ℚ)]

private def mixed_1100000000000000 : ℚ := (-103107/1024:ℚ)

private def form_1100000000000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000000 mixed_1100000000000000

private theorem check_1100000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000000) (cross:=mixed_1100000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000000) (ps:=profiles) box_1100000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt183 pt184 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap102Cap) (gy:=gap102Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) hp (by decide +kernel) hx hy)

private def box_1100000000000001 : RayRectangle := box_110000000000000.half true true

private def pw785 := cornerPower qLo qHi (33416621/33554432:ℚ) (9934982438275,9934982438279) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (662099/33554432:ℚ) (19856980014,19856980018) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (399955/33554432:ℚ) (8931948335,8931948338) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (32630189/33554432:ℚ) (9566959286019,9566959286025) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw208,pw196,![pw785,pw786,pw787,pw788]⟩

private def gap103Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw234.cert.values.hi

private theorem gap103 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap103Cap:ℝ) :=
  momentBlendGap_rational_separated pw234 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000001 : Fin 3 → ℚ := ![(-45741/32768:ℚ), (-79465/131072:ℚ), (-16059567/16777216:ℚ)]

private def mixed_1100000000000001 : ℚ := (19409/256:ℚ)

private def form_1100000000000001 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000001 mixed_1100000000000001

private theorem check_1100000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000001) (cross:=mixed_1100000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000001) (ps:=profiles) box_1100000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt183 pt46 pt185 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap102Cap) (gy:=gap103Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) hp (by decide +kernel) hx hy)

private theorem check_110000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_split box_110000000000000 true check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def box_1100000000000010 : RayRectangle := box_110000000000001.half true false

private def pw789 := cornerPower qLo qHi (16718003/16777216:ℚ) (9944118584492,9944118584496) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (190285/16777216:ℚ) (8255590294,8255590298) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (321357/16777216:ℚ) (18943446040,18943446044) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (16324787/16777216:ℚ) (9575969074235,9575969074241) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw196,pw208,![pw789,pw790,pw791,pw792]⟩

private def shift_1100000000000010 : Fin 3 → ℚ := ![(-17117/32768:ℚ), (-133185/131072:ℚ), (-16089961/16777216:ℚ)]

private def mixed_1100000000000010 : ℚ := (23627/512:ℚ)

private def form_1100000000000010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000010 mixed_1100000000000010

private theorem check_1100000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000010) (cross:=mixed_1100000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000010) (ps:=profiles) box_1100000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt184 pt185 pt76 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap103Cap) (gy:=gap102Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) hp (by decide +kernel) hx hy)

private def box_1100000000000011 : RayRectangle := box_110000000000001.half true true

private def box_11000000000000110 : RayRectangle := box_1100000000000011.half false false

private def pw793 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (16685883/16777216:ℚ) (9913854172291,9913854172294) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (222405/16777216:ℚ) (10570936864,10570936868) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (287941/16777216:ℚ) (15917733447,15917733450) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (16358203/16777216:ℚ) (9607055337693,9607055337699) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw793,pw208,![pw794,pw795,pw796,pw797]⟩

private def pw798 := cornerPower qLo qHi (16745537/16777216:ℚ) (9970089024042,9970089024046) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (293823/16777216:ℚ) (16436177112,16436177116) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (228287/16777216:ℚ) (11017463471,11017463474) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (16286785/16777216:ℚ) (9540661753133,9540661753139) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw793,pw196,![pw798,pw799,pw800,pw801]⟩

private def gap104Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw234.cert.values.hi

private theorem gap104 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap104Cap:ℝ) :=
  momentBlendGap_rational_separated pw234 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000000110 : Fin 3 → ℚ := ![(-36103/65536:ℚ), (-29015/131072:ℚ), (-16170325/16777216:ℚ)]

private def mixed_11000000000000110 : ℚ := (13593/512:ℚ)

private def form_11000000000000110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000110 mixed_11000000000000110

private theorem check_11000000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000110) (cross:=mixed_11000000000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000110) (ps:=profiles) box_11000000000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt185 pt186 pt188 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap104Cap) (gy:=gap103Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) hp (by decide +kernel) hx hy)

private def box_11000000000000111 : RayRectangle := box_1100000000000011.half false true

private def box_110000000000001110 : RayRectangle := box_11000000000000111.half true false

private def pw802 := cornerPower qLo qHi (33433117/33554432:ℚ) (9942756802904,9942756802908) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (514531/33554432:ℚ) (13315018007,13315018010) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (32646685/33554432:ℚ) (9574626122177,9574626122183) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw793,pw793,![pw802,pw803,pw803,pw804]⟩

private def pw805 := cornerPower qLo qHi (16750429/16777216:ℚ) (9974705839358,9974705839361) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (223395/16777216:ℚ) (10645614030,10645614034) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (288931/16777216:ℚ) (16004563128,16004563132) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (16291677/16777216:ℚ) (9545204167258,9545204167264) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw196,pw793,![pw805,pw806,pw807,pw808]⟩

private def pw809 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap105Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (1/64:ℚ) pw809.cert.values.hi

private theorem gap105 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap105Cap:ℝ) :=
  momentBlendGap_rational_separated pw809 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000001110 : Fin 3 → ℚ := ![(4149/32768:ℚ), (459/2048:ℚ), (-8150067/8388608:ℚ)]

private def mixed_110000000000001110 : ℚ := (-3501/256:ℚ)

private def form_110000000000001110 : CornerBilinear := cornerBilinearOf 2 shift_110000000000001110 mixed_110000000000001110

private theorem check_110000000000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000001110) (cross:=mixed_110000000000001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000001110) (ps:=profiles) box_110000000000001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt188 pt190 pt187 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap105Cap) (gy:=gap104Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) hp (by decide +kernel) hx hy)

private def box_110000000000001111 : RayRectangle := box_11000000000000111.half true true

private def box_1100000000000011110 : RayRectangle := box_110000000000001111.half false false

private def pw810 := cornerPower qLo qHi (7/512:ℚ) (11100880060,11100880063) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (33467417/33554432:ℚ) (9958929160614,9958929160618) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (480231/33554432:ℚ) (11935871509,11935871512) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (545767/33554432:ℚ) (14618742792,14618742795) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (32615449/33554432:ℚ) (9560110502734,9560110502739) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw810,pw793,![pw811,pw812,pw813,pw814]⟩

private def pw815 := cornerPower qLo qHi (33527057/33554432:ℚ) (9987072350361,9987072350364) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (551663/33554432:ℚ) (14869843112,14869843116) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (486127/33554432:ℚ) (12168967338,12168967342) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (32544017/33554432:ℚ) (9526946038790,9526946038796) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw810,pw196,![pw815,pw816,pw817,pw818]⟩

private def pw819 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap106Cap : ℚ := cornerBlendUpper qHi (3/256:ℚ) (7/512:ℚ) pw809.cert.values.hi

private theorem gap106 : MomentBlendGap criticalQ ((3/256:ℚ):ℝ) ((7/512:ℚ):ℝ) (gap106Cap:ℝ) :=
  momentBlendGap_rational_separated pw809 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000011110 : Fin 3 → ℚ := ![(3517/32768:ℚ), (17677/65536:ℚ), (-4076631/4194304:ℚ)]

private def mixed_1100000000000011110 : ℚ := (-1683/128:ℚ)

private def form_1100000000000011110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000011110 mixed_1100000000000011110

private theorem check_1100000000000011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000011110) (cross:=mixed_1100000000000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000011110) (ps:=profiles) box_1100000000000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt190 pt189 pt192 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap106Cap) (gy:=gap105Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap105) hp (by decide +kernel) hx hy)

private def box_1100000000000011111 : RayRectangle := box_110000000000001111.half false true

private def box_11000000000000111110 : RayRectangle := box_1100000000000011111.half true false

private def pw820 := cornerPower qLo qHi (8374415/8388608:ℚ) (9973196699492,9973196699495) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (128881/8388608:ℚ) (13355769494,13355769497) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (8145039/8388608:ℚ) (9543719345172,9543719345178) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw810,pw810,![pw820,pw821,pw821,pw822]⟩

private def pw823 := cornerPower qLo qHi (4191495/4194304:ℚ) (9989387303601,9989387303604) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (60153/4194304:ℚ) (11975012758,11975012761) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (68345/4194304:ℚ) (14660922346,14660922350) (by decide +kernel)

private def pw826 := cornerPower qLo qHi (4068615/4194304:ℚ) (9529221044904,9529221044910) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw196,pw810,![pw823,pw824,pw825,pw826]⟩

private def pw827 := cornerPower (2-qHi) (2-qLo) (512/7:ℚ) (59388349037068,59388349039789) (by decide +kernel)

private def gap107Cap : ℚ := cornerBlendUpper qHi (7/512:ℚ) (1/64:ℚ) pw827.cert.values.hi

private theorem gap107 : MomentBlendGap criticalQ ((7/512:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap107Cap:ℝ) :=
  momentBlendGap_rational_separated pw827 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000000111110 : Fin 3 → ℚ := ![(4481/32768:ℚ), (4269/16384:ℚ), (-8155367/8388608:ℚ)]

private def mixed_11000000000000111110 : ℚ := (-859/64:ℚ)

private def form_11000000000000111110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000111110 mixed_11000000000000111110

private theorem check_11000000000000111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000111110) (cross:=mixed_11000000000000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000111110) (ps:=profiles) box_11000000000000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt192 pt194 pt191 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap107Cap) (gy:=gap106Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap107) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap106) hp (by decide +kernel) hx hy)

private def box_11000000000000111111 : RayRectangle := box_1100000000000011111.half true true

private theorem check_11000000000000111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000111111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000000111111) (main:=2) ![(1091/1048576:ℚ), (1091/1048576:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011111 :=
  adaptiveCornerCheck_split box_1100000000000011111 true check_11000000000000111110 check_11000000000000111111

private theorem check_110000000000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001111 :=
  adaptiveCornerCheck_split box_110000000000001111 false check_1100000000000011110 check_1100000000000011111

private theorem check_11000000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000111 :=
  adaptiveCornerCheck_split box_11000000000000111 true check_110000000000001110 check_110000000000001111

private theorem check_1100000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011 :=
  adaptiveCornerCheck_split box_1100000000000011 false check_11000000000000110 check_11000000000000111

private theorem check_110000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_split box_110000000000001 true check_1100000000000010 check_1100000000000011

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def box_110000000000010 : RayRectangle := box_11000000000001.half false false

private def box_1100000000000100 : RayRectangle := box_110000000000010.half false false

private def box_11000000000001000 : RayRectangle := box_1100000000000100.half true false

private def pw828 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (32563/32768:ℚ) (9901024699242,9901024699246) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (973/32768:ℚ) (37951415519,37951415524) (by decide +kernel)

private def pw831 := cornerPower qLo qHi (205/32768:ℚ) (3215321168,3215321171) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (31795/32768:ℚ) (9533471848387,9533471848393) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw3,pw828,![pw829,pw830,pw831,pw832]⟩

private def pw833 := cornerPower qLo qHi (33338879/33554432:ℚ) (9898373800974,9898373800978) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (739841/33554432:ℚ) (23677339410,23677339414) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (346625/33554432:ℚ) (7119324770,7119324773) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (32683519/33554432:ℚ) (9591753618379,9591753618385) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw233,pw196,![pw833,pw834,pw835,pw836]⟩

private def pw837 := cornerPower qLo qHi (33432025/33554432:ℚ) (9942242087187,9942242087191) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (908839/33554432:ℚ) (32805526860,32805526864) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (253479/33554432:ℚ) (4335248876,4335248880) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (32514521/33554432:ℚ) (9513264041268,9513264041274) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw233,pw828,![pw837,pw838,pw839,pw840]⟩

private def gap108Cap : ℚ := 4*(pw248.cert.values.hi)

private theorem gap108 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap108Cap:ℝ) :=
  momentBlendGap_rational_uniform pw248 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap109Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw209.cert.values.hi

private theorem gap109 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap109Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001000 : Fin 3 → ℚ := ![(-313/8192:ℚ), (44417/131072:ℚ), (-16307331/16777216:ℚ)]

private def mixed_11000000000001000 : ℚ := (-6491/512:ℚ)

private def form_11000000000001000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001000 mixed_11000000000001000

private theorem check_11000000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001000) (cross:=mixed_11000000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001000) (ps:=profiles) box_11000000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt196 pt197 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap108Cap) (gy:=gap109Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap108) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap109) hp (by decide +kernel) hx hy)

private def box_11000000000001001 : RayRectangle := box_1100000000000100.half true true

private def pw841 := cornerPower qLo qHi (8378103/8388608:ℚ) (9980158887425,9980158887428) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (272649/8388608:ℚ) (43796510185,43796510190) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (43273/8388608:ℚ) (2368324670,2368324673) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (8083191/8388608:ℚ) (9429114619955,9429114619962) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw233,pw86,![pw841,pw842,pw843,pw844]⟩

private def pw845 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap110Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw845.cert.values.hi

private theorem gap110 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap110Cap:ℝ) :=
  momentBlendGap_rational_separated pw845 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001001 : Fin 3 → ℚ := ![(-2021/65536:ℚ), (57337/131072:ℚ), (-16346091/16777216:ℚ)]

private def mixed_11000000000001001 : ℚ := (-1663/128:ℚ)

private def form_11000000000001001 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001001 mixed_11000000000001001

private theorem check_11000000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001001) (cross:=mixed_11000000000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001001) (ps:=profiles) box_11000000000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt196 pt47 pt198 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw87,pw182,pw92] (by decide +kernel) (gx:=gap108Cap) (gy:=gap110Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap108) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap110) hp (by decide +kernel) hx hy)

private theorem check_1100000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000100 :=
  adaptiveCornerCheck_split box_1100000000000100 true check_11000000000001000 check_11000000000001001

private def box_1100000000000101 : RayRectangle := box_110000000000010.half false true

private def box_11000000000001010 : RayRectangle := box_1100000000000101.half true false

private def pw846 := cornerPower qLo qHi (33516229/33554432:ℚ) (9981960607790,9981960607794) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (824635/33554432:ℚ) (28120411509,28120411513) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (300347/33554432:ℚ) (5672782765,5672782768) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (32467653/33554432:ℚ) (9491538808867,9491538808874) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw208,pw828,![pw846,pw847,pw848,pw849]⟩

private def gap111Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw249.cert.values.hi

private theorem gap111 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap111Cap:ℝ) :=
  momentBlendGap_rational_separated pw249 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000001010 : Fin 3 → ℚ := ![(359/32768:ℚ), (11097/32768:ℚ), (-16310553/16777216:ℚ)]

private def mixed_11000000000001010 : ℚ := (-3231/256:ℚ)

private def form_11000000000001010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000001010 mixed_11000000000001010

private theorem check_11000000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001010) (cross:=mixed_11000000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001010) (ps:=profiles) box_11000000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt197 pt198 pt186 pt200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap111Cap) (gy:=gap109Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap111) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap109) hp (by decide +kernel) hx hy)

private def box_11000000000001011 : RayRectangle := box_1100000000000101.half true true

private theorem check_11000000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000001011) (main:=2) ![(147/1048576:ℚ), (323/131072:ℚ), (1:ℚ)] ![(121/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000101 :=
  adaptiveCornerCheck_split box_1100000000000101 true check_11000000000001010 check_11000000000001011

private theorem check_110000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000010 :=
  adaptiveCornerCheck_split box_110000000000010 false check_1100000000000100 check_1100000000000101

private def box_110000000000011 : RayRectangle := box_11000000000001.half false true

private def box_1100000000000110 : RayRectangle := box_110000000000011.half true false

private def box_11000000000001100 : RayRectangle := box_1100000000000110.half false false

private def box_110000000000011000 : RayRectangle := box_11000000000001100.half true false

private def pw850 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw851 := cornerPower qLo qHi (16734011/16777216:ℚ) (9959214503541,9959214503544) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (370885/16777216:ℚ) (23775260597,23775260601) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (174277/16777216:ℚ) (7182222637,7182222640) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (16275259/16777216:ℚ) (9529962564822,9529962564828) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw208,pw850,![pw851,pw852,pw853,pw854]⟩

private def pw855 := cornerPower qLo qHi (8386433/8388608:ℚ) (9995890817634,9995890817637) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (166015/8388608:ℚ) (19950275956,19950275959) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (100479/8388608:ℚ) (9001459344,9001459347) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (8124289/8388608:ℚ) (9505212516742,9505212516749) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw793,pw850,![pw855,pw856,pw857,pw858]⟩

private def gap112Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw209.cert.values.hi

private theorem gap112 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap112Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000011000 : Fin 3 → ℚ := ![(4111/65536:ℚ), (20649/65536:ℚ), (-16310951/16777216:ℚ)]

private def mixed_110000000000011000 : ℚ := (-3257/256:ℚ)

private def form_110000000000011000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000011000 mixed_110000000000011000

private theorem check_110000000000011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011000) (cross:=mixed_110000000000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011000) (ps:=profiles) box_110000000000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt186 pt201 pt189 pt202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap104Cap) (gy:=gap112Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap112) hp (by decide +kernel) hx hy)

private def box_110000000000011001 : RayRectangle := box_11000000000001100.half true true

private theorem check_110000000000011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000011001) (main:=2) ![(445/1048576:ℚ), (965/524288:ℚ), (1:ℚ)] ![(919/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001100 :=
  adaptiveCornerCheck_split box_11000000000001100 true check_110000000000011000 check_110000000000011001

private def box_11000000000001101 : RayRectangle := box_1100000000000110.half false true

private theorem check_11000000000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000001101) (main:=2) ![(213/262144:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (43/16384:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000110 :=
  adaptiveCornerCheck_split box_1100000000000110 false check_11000000000001100 check_11000000000001101

private def box_1100000000000111 : RayRectangle := box_110000000000011.half true true

private theorem check_1100000000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000000111) (main:=2) ![(445/1048576:ℚ), (323/131072:ℚ), (1:ℚ)] ![(1449/1048576:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000011 :=
  adaptiveCornerCheck_split box_110000000000011 true check_1100000000000110 check_1100000000000111

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_split box_11000000000001 false check_110000000000010 check_110000000000011

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def box_110000000000100 : RayRectangle := box_11000000000010.half true false

private def box_1100000000001000 : RayRectangle := box_110000000000100.half true false

private def box_11000000000010000 : RayRectangle := box_1100000000001000.half false false

private def pw859 := cornerPower qLo qHi (16683741/16777216:ℚ) (9911837127773,9911837127776) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (159011/16777216:ℚ) (6210933788,6210933791) (by decide +kernel)

private def pw861 := cornerPower qLo qHi (355619/16777216:ℚ) (22242975559,22242975563) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (16356061/16777216:ℚ) (9605061560961,9605061560966) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw196,pw233,![pw859,pw860,pw861,pw862]⟩

private def pw863 := cornerPower qLo qHi (33396229/33554432:ℚ) (9925375038617,9925375038620) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (158203/33554432:ℚ) (2053662097,2053662100) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (944635/33554432:ℚ) (34876914428,34876914432) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (32609797/33554432:ℚ) (9557484841560,9557484841566) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw828,pw3,![pw863,pw864,pw865,pw866]⟩

private def pw867 := cornerPower qLo qHi (33477079/33554432:ℚ) (9963486518568,9963486518571) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (208425/33554432:ℚ) (3179103185,3179103188) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (863785/33554432:ℚ) (30265579169,30265579173) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (32559575/33554432:ℚ) (9534165686767,9534165686773) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw828,pw233,![pw867,pw868,pw869,pw870]⟩

private def shift_11000000000010000 : Fin 3 → ℚ := ![(275/32768:ℚ), (-76439/65536:ℚ), (-16229097/16777216:ℚ)]

private def mixed_11000000000010000 : ℚ := (20375/512:ℚ)

private def form_11000000000010000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010000 mixed_11000000000010000

private theorem check_11000000000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010000) (cross:=mixed_11000000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010000) (ps:=profiles) box_11000000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt203 pt204 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap109Cap) (gy:=gap108Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap109) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap108) hp (by decide +kernel) hx hy)

private def box_11000000000010001 : RayRectangle := box_1100000000001000.half false true

private def box_110000000000100010 : RayRectangle := box_11000000000010001.half true false

private def pw871 := cornerPower qLo qHi (33437235/33554432:ℚ) (9944697916393,9944697916396) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (182733/33554432:ℚ) (2580781504,2580781507) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (903629/33554432:ℚ) (32507958045,32507958049) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (32585267/33554432:ℚ) (9546092408337,9546092408343) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw828,pw248,![pw871,pw872,pw873,pw874]⟩

private def pw875 := cornerPower qLo qHi (8381183/8388608:ℚ) (9985974669977,9985974669980) (by decide +kernel)

private def pw876 := cornerPower qLo qHi (23809/8388608:ℚ) (918716988,918716991) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (269569/8388608:ℚ) (43014944028,43014944033) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (8102655/8388608:ℚ) (9465126419031,9465126419037) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw86,pw248,![pw875,pw876,pw877,pw878]⟩

private def gap113Cap : ℚ := 4*(pw819.cert.values.hi)

private theorem gap113 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap113Cap:ℝ) :=
  momentBlendGap_rational_uniform pw819 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000100010 : Fin 3 → ℚ := ![(48767/131072:ℚ), (3669/16384:ℚ), (-8186049/8388608:ℚ)]

private def mixed_110000000000100010 : ℚ := (-649/32:ℚ)

private def form_110000000000100010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000100010 mixed_110000000000100010

private theorem check_110000000000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000100010) (cross:=mixed_110000000000100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000100010) (ps:=profiles) box_110000000000100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt204 pt206 pt77 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw87,pw92] (by decide +kernel) (gx:=gap110Cap) (gy:=gap113Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap110) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap113) hp (by decide +kernel) hx hy)

private def box_110000000000100011 : RayRectangle := box_11000000000010001.half true true

private def box_1100000000001000110 : RayRectangle := box_110000000000100011.half false false

private def pw879 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (4185429/4194304:ℚ) (9966483511587,9966483511590) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (17067/4194304:ℚ) (1626083476,1626083479) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (123563/4194304:ℚ) (37478710307,37478710311) (by decide +kernel)

private def pw883 := cornerPower qLo qHi (4062549/4194304:ℚ) (9506712742539,9506712742545) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw879,pw248,![pw880,pw881,pw882,pw883]⟩

private def pw884 := cornerPower qLo qHi (1047675/1048576:ℚ) (9986384465444,9986384465447) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (4997/1048576:ℚ) (2088769538,2088769541) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (29573/1048576:ℚ) (34976506769,34976506773) (by decide +kernel)

private def pw887 := cornerPower qLo qHi (1014907/1048576:ℚ) (9495881183816,9495881183822) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw879,pw233,![pw884,pw885,pw886,pw887]⟩

private def gap114Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw845.cert.values.hi

private theorem gap114 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap114Cap:ℝ) :=
  momentBlendGap_rational_separated pw845 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw888 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap115Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (1/256:ℚ) pw888.cert.values.hi

private theorem gap115 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap115Cap:ℝ) :=
  momentBlendGap_rational_separated pw888 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001000110 : Fin 3 → ℚ := ![(21663/65536:ℚ), (1717/8192:ℚ), (-16356937/16777216:ℚ)]

private def mixed_1100000000001000110 : ℚ := (-581/32:ℚ)

private def form_1100000000001000110 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001000110 mixed_1100000000001000110

private theorem check_1100000000001000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001000110) (cross:=mixed_1100000000001000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001000110) (ps:=profiles) box_1100000000001000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt206 pt205 pt208 pt209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap114Cap) (gy:=gap115Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap114) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap115) hp (by decide +kernel) hx hy)

private def box_1100000000001000111 : RayRectangle := box_110000000000100011.half false true

private theorem check_1100000000001000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001000111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000001000111) (main:=2) ![(827/262144:ℚ), (3/65536:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (81/524288:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100011 :=
  adaptiveCornerCheck_split box_110000000000100011 false check_1100000000001000110 check_1100000000001000111

private theorem check_11000000000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010001 :=
  adaptiveCornerCheck_split box_11000000000010001 true check_110000000000100010 check_110000000000100011

private theorem check_1100000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001000 :=
  adaptiveCornerCheck_split box_1100000000001000 false check_11000000000010000 check_11000000000010001

private def box_1100000000001001 : RayRectangle := box_110000000000100.half true true

private def box_11000000000010010 : RayRectangle := box_1100000000001001.half false false

private def box_110000000000100100 : RayRectangle := box_11000000000010010.half false false

private def pw889 := cornerPower qLo qHi (4178035/4194304:ℚ) (9938591752916,9938591752919) (by decide +kernel)

private def pw890 := cornerPower qLo qHi (32653/4194304:ℚ) (4547065625,4547065628) (by decide +kernel)

private def pw891 := cornerPower qLo qHi (98189/4194304:ℚ) (26035432349,26035432353) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (4079731/4194304:ℚ) (9570518673024,9570518673030) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw850,pw233,![pw889,pw890,pw891,pw892]⟩

private def pw893 := cornerPower qLo qHi (16748315/16777216:ℚ) (9972710659254,9972710659257) (by decide +kernel)

private def pw894 := cornerPower qLo qHi (159973/16777216:ℚ) (6270594846,6270594849) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (356581/16777216:ℚ) (22338418836,22338418840) (by decide +kernel)

private def pw896 := cornerPower qLo qHi (16289563/16777216:ℚ) (9543241137323,9543241137329) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw850,pw208,![pw893,pw894,pw895,pw896]⟩

private def shift_110000000000100100 : Fin 3 → ℚ := ![(3141/16384:ℚ), (3079/16384:ℚ), (-8154927/8388608:ℚ)]

private def mixed_110000000000100100 : ℚ := (-1913/128:ℚ)

private def form_110000000000100100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000100100 mixed_110000000000100100

private theorem check_110000000000100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000100100) (cross:=mixed_110000000000100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000100100) (ps:=profiles) box_110000000000100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt203 pt187 pt210 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap112Cap) (gy:=gap111Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap112) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap111) hp (by decide +kernel) hx hy)

private def box_110000000000100101 : RayRectangle := box_11000000000010010.half false true

private def box_1100000000001001010 : RayRectangle := box_110000000000100101.half true false

private def pw897 := cornerPower qLo qHi (3/512:ℚ) (2898197679,2898197682) (by decide +kernel)

private def pw898 := cornerPower qLo qHi (33460953/33554432:ℚ) (9955880660241,9955880660245) (by decide +kernel)

private def pw899 := cornerPower qLo qHi (290087/33554432:ℚ) (5368724195,5368724198) (by decide +kernel)

private def pw900 := cornerPower qLo qHi (748839/33554432:ℚ) (24135374792,24135374796) (by decide +kernel)

private def pw901 := cornerPower qLo qHi (32608985/33554432:ℚ) (9557107645298,9557107645304) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw850,pw897,![pw898,pw899,pw900,pw901]⟩

private def pw902 := cornerPower qLo qHi (33515813/33554432:ℚ) (9981764239460,9981764239463) (by decide +kernel)

private def pw903 := cornerPower qLo qHi (235227/33554432:ℚ) (3851007541,3851007544) (by decide +kernel)

private def pw904 := cornerPower qLo qHi (825051/33554432:ℚ) (28142898757,28142898761) (by decide +kernel)

private def pw905 := cornerPower qLo qHi (32532773/33554432:ℚ) (9521729547522,9521729547528) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw828,pw897,![pw902,pw903,pw904,pw905]⟩

private def pw906 := cornerPower (2-qHi) (2-qLo) (256/5:ℚ) (51216645477145,51216645479297) (by decide +kernel)

private def gap116Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (3/128:ℚ) pw906.cert.values.hi

private theorem gap116 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap116Cap:ℝ) :=
  momentBlendGap_rational_separated pw906 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap117Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (3/512:ℚ) pw249.cert.values.hi

private theorem gap117 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((3/512:ℚ):ℝ) (gap117Cap:ℝ) :=
  momentBlendGap_rational_separated pw249 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001001010 : Fin 3 → ℚ := ![(16859/65536:ℚ), (25/128:ℚ), (-16330333/16777216:ℚ)]

private def mixed_1100000000001001010 : ℚ := (-2061/128:ℚ)

private def form_1100000000001001010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001001010 mixed_1100000000001001010

private theorem check_1100000000001001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001001010) (cross:=mixed_1100000000001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001001010) (ps:=profiles) box_1100000000001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt210 pt212 pt205 pt213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap116Cap) (gy:=gap117Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap116) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap117) hp (by decide +kernel) hx hy)

private def box_1100000000001001011 : RayRectangle := box_110000000000100101.half true true

private def box_11000000000010010110 : RayRectangle := box_1100000000001001011.half false false

private def pw907 := cornerPower qLo qHi (11/512:ℚ) (22723596135,22723596139) (by decide +kernel)

private def pw908 := cornerPower qLo qHi (33488881/33554432:ℚ) (9969054312564,9969054312567) (by decide +kernel)

private def pw909 := cornerPower qLo qHi (262159/33554432:ℚ) (4572888402,4572888405) (by decide +kernel)

private def pw910 := cornerPower qLo qHi (786447/33554432:ℚ) (26084567661,26084567665) (by decide +kernel)

private def pw911 := cornerPower qLo qHi (32571377/33554432:ℚ) (9539643719300,9539643719306) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw907,pw897,![pw908,pw909,pw910,pw911]⟩

private def pw912 := cornerPower qLo qHi (8381385/8388608:ℚ) (9986356138369,9986356138372) (by decide +kernel)

private def pw913 := cornerPower qLo qHi (72759/8388608:ℚ) (5396588178,5396588181) (by decide +kernel)

private def pw914 := cornerPower qLo qHi (187447/8388608:ℚ) (24183871440,24183871444) (by decide +kernel)

private def pw915 := cornerPower qLo qHi (8135625/8388608:ℚ) (9526242187034,9526242187040) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw907,pw208,![pw912,pw913,pw914,pw915]⟩

private def gap118Cap : ℚ := cornerBlendUpper qHi (5/256:ℚ) (11/512:ℚ) pw906.cert.values.hi

private theorem gap118 : MomentBlendGap criticalQ ((5/256:ℚ):ℝ) ((11/512:ℚ):ℝ) (gap118Cap:ℝ) :=
  momentBlendGap_rational_separated pw906 (B:=(5/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw916 := cornerPower (2-qHi) (2-qLo) (512/3:ℚ) (84416125864086,84416125868715) (by decide +kernel)

private def gap119Cap : ℚ := cornerBlendUpper qHi (3/512:ℚ) (1/128:ℚ) pw916.cert.values.hi

private theorem gap119 : MomentBlendGap criticalQ ((3/512:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap119Cap:ℝ) :=
  momentBlendGap_rational_separated pw916 (B:=(3/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010010110 : Fin 3 → ℚ := ![(3893/16384:ℚ), (6911/32768:ℚ), (-8163443/8388608:ℚ)]

private def mixed_11000000000010010110 : ℚ := (-491/32:ℚ)

private def form_11000000000010010110 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010010110 mixed_11000000000010010110

private theorem check_11000000000010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010010110) (cross:=mixed_11000000000010010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010010110) (ps:=profiles) box_11000000000010010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt212 pt211 pt214 pt215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap118Cap) (gy:=gap119Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap118) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap119) hp (by decide +kernel) hx hy)

private def box_11000000000010010111 : RayRectangle := box_1100000000001001011.half false true

private theorem check_11000000000010010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010010111 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000010010111) (main:=2) ![(2249/1048576:ℚ), (281/1048576:ℚ), (1:ℚ)] ![(43/16384:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001011 :=
  adaptiveCornerCheck_split box_1100000000001001011 false check_11000000000010010110 check_11000000000010010111

private theorem check_110000000000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100101 :=
  adaptiveCornerCheck_split box_110000000000100101 true check_1100000000001001010 check_1100000000001001011

private theorem check_11000000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010010 :=
  adaptiveCornerCheck_split box_11000000000010010 false check_110000000000100100 check_110000000000100101

private def box_11000000000010011 : RayRectangle := box_1100000000001001.half false true

private theorem check_11000000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000010011) (main:=2) ![(323/131072:ℚ), (147/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (121/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001001 :=
  adaptiveCornerCheck_split box_1100000000001001 false check_11000000000010010 check_11000000000010011

private theorem check_110000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000100 :=
  adaptiveCornerCheck_split box_110000000000100 true check_1100000000001000 check_1100000000001001

private def box_110000000000101 : RayRectangle := box_11000000000010.half true true

private def box_1100000000001010 : RayRectangle := box_110000000000101.half false false

private def box_11000000000010100 : RayRectangle := box_1100000000001010.half true false

private def box_110000000000101000 : RayRectangle := box_11000000000010100.half false false

private def box_1100000000001010000 : RayRectangle := box_110000000000101000.half true false

private def pw917 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw918 := cornerPower qLo qHi (2091805/2097152:ℚ) (9959619176864,9959619176867) (by decide +kernel)

private def pw919 := cornerPower qLo qHi (25827/2097152:ℚ) (9406443080,9406443083) (by decide +kernel)

private def pw920 := cornerPower qLo qHi (38115/2097152:ℚ) (17430863532,17430863536) (by decide +kernel)

private def pw921 := cornerPower qLo qHi (2038557/2097152:ℚ) (9560790189111,9560790189117) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw196,pw917,![pw918,pw919,pw920,pw921]⟩

private def pw922 := cornerPower qLo qHi (33531343/33554432:ℚ) (9989095975934,9989095975937) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (350769/33554432:ℚ) (7254697477,7254697481) (by decide +kernel)

private def pw924 := cornerPower qLo qHi (678449/33554432:ℚ) (20639763986,20639763990) (by decide +kernel)

private def pw925 := cornerPower qLo qHi (32548303/33554432:ℚ) (9528934744101,9528934744107) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw850,pw917,![pw922,pw923,pw924,pw925]⟩

private def gap120Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (5/512:ℚ) pw234.cert.values.hi

private theorem gap120 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((5/512:ℚ):ℝ) (gap120Cap:ℝ) :=
  momentBlendGap_rational_separated pw234 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000001010000 : Fin 3 → ℚ := ![(3067/16384:ℚ), (3625/16384:ℚ), (-8157111/8388608:ℚ)]

private def mixed_1100000000001010000 : ℚ := (-1839/128:ℚ)

private def form_1100000000001010000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000001010000 mixed_1100000000001010000

private theorem check_1100000000001010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001010000) (cross:=mixed_1100000000001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001010000) (ps:=profiles) box_1100000000001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt187 pt216 pt211 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap112Cap) (gy:=gap120Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap112) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap120) hp (by decide +kernel) hx hy)

private def box_1100000000001010001 : RayRectangle := box_110000000000101000.half true true

private def box_11000000000010100010 : RayRectangle := box_1100000000001010001.half false false

private def pw926 := cornerPower qLo qHi (9/512:ℚ) (16532833861,16532833865) (by decide +kernel)

private def pw927 := cornerPower qLo qHi (16750281/16777216:ℚ) (9974566153080,9974566153083) (by decide +kernel)

private def pw928 := cornerPower qLo qHi (190775/16777216:ℚ) (8289310134,8289310138) (by decide +kernel)

private def pw929 := cornerPower qLo qHi (321847/16777216:ℚ) (18989247560,18989247564) (by decide +kernel)

private def pw930 := cornerPower qLo qHi (16291529/16777216:ℚ) (9545066731740,9545066731746) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw926,pw917,![pw927,pw928,pw929,pw930]⟩

private def pw931 := cornerPower qLo qHi (16766715/16777216:ℚ) (9990081403221,9990081403225) (by decide +kernel)

private def pw932 := cornerPower qLo qHi (207109/16777216:ℚ) (9442041463,9442041467) (by decide +kernel)

private def pw933 := cornerPower qLo qHi (305413/16777216:ℚ) (17475552897,17475552900) (by decide +kernel)

private def pw934 := cornerPower qLo qHi (16275195/16777216:ℚ) (9529903168199,9529903168205) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw926,pw793,![pw931,pw932,pw933,pw934]⟩

private def gap121Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (9/512:ℚ) pw209.cert.values.hi

private theorem gap121 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((9/512:ℚ):ℝ) (gap121Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw935 := cornerPower (2-qHi) (2-qLo) (512/5:ℚ) (68288860636171,68288860639544) (by decide +kernel)

private def gap122Cap : ℚ := cornerBlendUpper qHi (5/512:ℚ) (3/256:ℚ) pw935.cert.values.hi

private theorem gap122 : MomentBlendGap criticalQ ((5/512:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap122Cap:ℝ) :=
  momentBlendGap_rational_separated pw935 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000010100010 : Fin 3 → ℚ := ![(173/1024:ℚ), (3955/16384:ℚ), (-8156959/8388608:ℚ)]

private def mixed_11000000000010100010 : ℚ := (-445/32:ℚ)

private def form_11000000000010100010 : CornerBilinear := cornerBilinearOf 2 shift_11000000000010100010 mixed_11000000000010100010

private theorem check_11000000000010100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010100010) (cross:=mixed_11000000000010100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010100010) (ps:=profiles) box_11000000000010100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt216 pt191 pt218 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw182,pw182,pw92] (by decide +kernel) (gx:=gap121Cap) (gy:=gap122Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap121) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap122) hp (by decide +kernel) hx hy)

private def box_11000000000010100011 : RayRectangle := box_1100000000001010001.half false true

private theorem check_11000000000010100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000010100011) (main:=2) ![(1631/1048576:ℚ), (159/262144:ℚ), (1:ℚ)] ![(1031/524288:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010001 :=
  adaptiveCornerCheck_split box_1100000000001010001 false check_11000000000010100010 check_11000000000010100011

private theorem check_110000000000101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101000 :=
  adaptiveCornerCheck_split box_110000000000101000 true check_1100000000001010000 check_1100000000001010001

private def box_110000000000101001 : RayRectangle := box_11000000000010100.half false true

private theorem check_110000000000101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101001 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_110000000000101001) (main:=2) ![(965/524288:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(43/16384:ℚ), (919/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_11000000000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010100 :=
  adaptiveCornerCheck_split box_11000000000010100 false check_110000000000101000 check_110000000000101001

private def box_11000000000010101 : RayRectangle := box_1100000000001010.half true true

private theorem check_11000000000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010101 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000010101) (main:=2) ![(1351/1048576:ℚ), (213/262144:ℚ), (1:ℚ)] ![(43/16384:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001010 :=
  adaptiveCornerCheck_split box_1100000000001010 true check_11000000000010100 check_11000000000010101

private def box_1100000000001011 : RayRectangle := box_110000000000101.half false true

private theorem check_1100000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_1100000000001011) (main:=2) ![(323/131072:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_110000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000101 :=
  adaptiveCornerCheck_split box_110000000000101 false check_1100000000001010 check_1100000000001011

private theorem check_11000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_split box_11000000000010 true check_110000000000100 check_110000000000101

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private theorem check_11000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_omitted_mixed (r:=box_11000000000011) (main:=2) ![(1351/1048576:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(1085/262144:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)], ![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3972640069/8388608000:ℚ), (697009273/1677721600:ℚ), (465460783/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(496492903/1048576000:ℚ), (1789220273/4194304000:ℚ), (83822423/838860800:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812941409/1677721600:ℚ), (8714179/20971520:ℚ), (167645871/1677721600:ℚ)], ![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)], ![(25398609/52428800:ℚ), (894816149/2097152000:ℚ), (186391491/2097152000:ℚ)]]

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


end HlawkaLowerHigh7QuadraticMixedChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)], ![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3972640069/8388608000:ℚ), (697009273/1677721600:ℚ), (465460783/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(496492903/1048576000:ℚ), (1789220273/4194304000:ℚ), (83822423/838860800:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812941409/1677721600:ℚ), (8714179/20971520:ℚ), (167645871/1677721600:ℚ)], ![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)], ![(25398609/52428800:ℚ), (894816149/2097152000:ℚ), (186391491/2097152000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh7QuadraticMixedChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

