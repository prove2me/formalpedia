-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:14:30.293406+00:00
-- url     : https://prove2.me/submissions/671b7dea-8a62-4d24-8cae-2af31d081d1a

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip11010Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (1/4:ℚ), (1/4:ℚ), (3/100:ℚ)],![(6843213/25000000:ℚ), (276492217/1000000000:ℚ), (449779263/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (13/50:ℚ), (13/50:ℚ), (1/100:ℚ)],![(266621683/1000000000:ℚ), (133182737/500000000:ℚ), (467012843/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (229/800:ℚ), (171/800:ℚ), (3/100:ℚ)],![(29765151/125000000:ℚ), (154102443/500000000:ℚ), (226836953/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (229/800:ℚ), (187/800:ℚ), (1/100:ℚ)],![(30064509/125000000:ℚ), (292002093/1000000000:ℚ), (93496367/200000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)],![(33239959/125000000:ℚ), (26586919/100000000:ℚ), (234105569/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1/4:ℚ), (1/4:ℚ), (1/100:ℚ)],![(128303961/500000000:ℚ), (256850763/1000000000:ℚ), (97308263/200000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (229/800:ℚ), (31/160:ℚ), (3/100:ℚ)],![(110195389/500000000:ℚ), (311386867/1000000000:ℚ), (93644471/200000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (229/800:ℚ), (171/800:ℚ), (1/100:ℚ)],![(221066093/1000000000:ℚ), (292458301/1000000000:ℚ), (243237803/500000000:ℚ)]⟩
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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (2404283/8388608:ℚ) (1379856781681,1379856781702) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (14372933/8388608:ℚ) (23477518930437,23477518930575) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (3320291/33554432:ℚ) (255733891603,255733891613) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (20097507/33554432:ℚ) (4437875745131,4437875745158) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (47011357/33554432:ℚ) (17065630886754,17065630886819) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3792291/33554432:ℚ) (315704703102,315704703112) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (29762141/33554432:ℚ) (8268868477492,8268868477506) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (37346723/33554432:ℚ) (11849632767611,11849632767627) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (252791/33554432:ℚ) (4316613660,4316613663) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16524425/33554432:ℚ) (3254080048966,3254080048993) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (17030007/33554432:ℚ) (3413288257167,3413288257195) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (33301641/33554432:ℚ) (9880856133720,9880856133724) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(15455893/16777216:ℚ), (12479343/16777216:ℚ), (2171763/4194304:ℚ)]

private def mixed_000 : ℚ := (2251759/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 1 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw21 := cornerPower qLo qHi (2955/524288:ℚ) (2725207847,2725207850) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (521333/524288:ℚ) (9910815480014,9910815480017) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (527243/524288:ℚ) (10089479045433,10089479045436) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw21,pw22,pw23,pw21]⟩

private def pw24 := cornerPower qLo qHi (601411/16777216:ℚ) (51151666687,51151666692) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (8990019/16777216:ℚ) (3719972179388,3719972179416) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (16175805/16777216:ℚ) (9437827069728,9437827069735) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw26,pw25]⟩

private def pw27 := cornerPower qLo qHi (761121/16777216:ℚ) (74297373012,74297373017) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (16016095/16777216:ℚ) (9290562074355,9290562074362) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (9149729/16777216:ℚ) (3825259349786,3825259349814) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (7627487/16777216:ℚ) (2866859715302,2866859715329) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(3527743/4194304:ℚ), (3480463/4194304:ℚ), (6447891/8388608:ℚ)]

private def mixed_0010 : ℚ := (784347/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 1 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw35 := cornerPower qLo qHi (10947/16777216:ℚ) (89376053,89376056) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (12571965/16777216:ℚ) (6329620585739,6329620585762) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (12593859/16777216:ℚ) (6347100516991,6347100517014) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (8377661/16777216:ℚ) (3326441462487,3326441462514) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (2182369/33554432:ℚ) (131501921381,131501921388) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (22983455/33554432:ℚ) (5489538789823,5489538789848) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (10570977/33554432:ℚ) (1602978548272,1602978548295) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (31372063/33554432:ℚ) (8988936167716,8988936167726) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(5523271/8388608:ℚ), (12665269/16777216:ℚ), (1132363/2097152:ℚ)]

private def mixed_00110 : ℚ := (-352431/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw46,pw47,pw32] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw48 := cornerPower qLo qHi (165759/8388608:ℚ) (19901538307,19901538310) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (6125697/8388608:ℚ) (6075725064988,6075725065011) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (4360063/8388608:ℚ) (3544526251008,3544526251035) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw50,pw49]⟩

private def pw51 := cornerPower qLo qHi (2781553/33554432:ℚ) (193162318218,193162318226) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (30772879/33554432:ℚ) (8718350320757,8718350320768) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (11170161/33554432:ℚ) (1749357357370,1749357357394) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (22384271/33554432:ℚ) (5264445065924,5264445065950) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(2934993/4194304:ℚ), (398011/524288:ℚ), (728809/2097152:ℚ)]

private def mixed_001110 : ℚ := (-618169/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 1 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw47,pw55,pw46] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half false true

private def pw56 := cornerPower qLo qHi (2404283/16777216:ℚ) (459952260559,459952260572) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (14372933/16777216:ℚ) (7825839643520,7825839643536) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw56,pw57,pw56,pw57]⟩

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_001111 : Fin 3 → ℚ := ![(2167291/4194304:ℚ), (5984325/8388608:ℚ), (1568107/4194304:ℚ)]

private def mixed_001111 : ℚ := (-15865/32768:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 1 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw59,pw60,pw59] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw61 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw61,pw61,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (9606153/33554432:ℚ) (1377360893328,1377360893350) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (7171063/33554432:ℚ) (866585584183,866585584201) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (57502711/33554432:ℚ) (23484625382640,23484625382778) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw63,pw64,pw64,pw65]⟩

private def gap5Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(2038525/16777216:ℚ), (12479343/16777216:ℚ), (2171763/4194304:ℚ)]

private def mixed_010 : ℚ := (-5385329/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw16,pw66,pw67] (by decide +kernel) (gx:=gap5Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def pw68 := cornerPower qLo qHi (4535179/8388608:ℚ) (3772799277645,3772799277672) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (3853429/8388608:ℚ) (2914286502195,2914286502222) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (12242037/8388608:ℚ) (18205115858317,18205115858393) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw68,pw69,pw69,pw70]⟩

private def pw71 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_011 : Fin 3 → ℚ := ![(1722533/8388608:ℚ), (5984325/8388608:ℚ), (3832833/8388608:ℚ)]

private def mixed_011 : ℚ := (-994697/2097152:ℚ)

private def form_011 : CornerBilinear := cornerBilinearOf 1 shift_011 mixed_011

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011) (cross:=mixed_011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011) (ps:=profiles) box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt11 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw71,pw60,pw19] (by decide +kernel) (gx:=gap5Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def box_100000 : RayRectangle := box_10000.half true false

private def pw72 := cornerPower qLo qHi (234975/4194304:ℚ) (103800707843,103800707849) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (4483617/4194304:ℚ) (11115119820652,11115119820663) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (3904991/4194304:ℚ) (8929003110480,8929003110490) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw43,![pw72,pw73,pw74,pw72]⟩

private def pw75 := cornerPower qLo qHi (255507/2097152:ℚ) (355618478567,355618478578) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (2103789/2097152:ℚ) (10050206799429,10050206799432) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1041939/2097152:ℚ) (3299955034966,3299955034993) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (793069/2097152:ℚ) (2141116632356,2141116632381) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap6Cap : ℚ := 4*(pw79.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw79 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_100000 : Fin 3 → ℚ := ![(3527743/4194304:ℚ), (3480463/4194304:ℚ), (-335977/524288:ℚ)]

private def mixed_100000 : ℚ := (-437595/524288:ℚ)

private def form_100000 : CornerBilinear := cornerBilinearOf 1 shift_100000 mixed_100000

private theorem check_100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100000) (cross:=mixed_100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100000) (ps:=profiles) box_100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt15 pt6 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw80,pw81,pw82] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_100001 : RayRectangle := box_10000.half true true

private def pw83 := cornerPower qLo qHi (2925865/33554432:ℚ) (209285525047,209285525056) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (39017175/33554432:ℚ) (12700605971653,12700605971677) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (28091689/33554432:ℚ) (7545451131585,7545451131602) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw83,pw84,pw85,pw83]⟩

private def pw86 := cornerPower qLo qHi (5781551/33554432:ℚ) (615964059276,615964059291) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (36161489/33554432:ℚ) (11259149776003,11259149776015) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (14170159/33554432:ℚ) (2550523898182,2550523898208) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (10995665/33554432:ℚ) (1706242159198,1706242159222) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw86,pw87,pw88,pw89]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw31.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_100001 : Fin 3 → ℚ := ![(3413835/4194304:ℚ), (12821605/16777216:ℚ), (-243661/2097152:ℚ)]

private def mixed_100001 : ℚ := (-323687/524288:ℚ)

private def form_100001 : CornerBilinear := cornerBilinearOf 1 shift_100001 mixed_100001

private theorem check_100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100001) (cross:=mixed_100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100001) (ps:=profiles) box_100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw91,pw59,pw92] (by decide +kernel) (gx:=gap1Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_split box_10000 true check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def pw93 := cornerPower qLo qHi (1350461/8388608:ℚ) (553089351034,553089351048) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (11232451/8388608:ℚ) (15883598043180,15883598043232) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (5544765/8388608:ℚ) (5188156101403,5188156101429) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw93,pw94,pw95,pw93]⟩

private def pw96 := cornerPower qLo qHi (4532769/16777216:ℚ) (1256540709039,1256540709059) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (20633055/16777216:ℚ) (13880298318857,13880298318891) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (3855839/16777216:ℚ) (972391951157,972391951176) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw96,pw97,pw96,pw98]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(3170465/4194304:ℚ), (6115987/8388608:ℚ), (102309/4194304:ℚ)]

private def mixed_10001 : ℚ := (-101001/262144:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 1 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw100,pw101,pw102] (by decide +kernel) (gx:=gap1Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def box_10010000 : RayRectangle := box_1001000.half true false

private def pw103 := cornerPower qLo qHi (591937/8388608:ℚ) (149641251727,149641251734) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (8320959/8388608:ℚ) (9872484273153,9872484273157) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (4261953/8388608:ℚ) (3418946112956,3418946112984) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (3602367/8388608:ℚ) (2619130775574,2619130775601) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw79,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (3480515/33554432:ℚ) (275567685186,275567685196) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (32171069/33554432:ℚ) (9354485637271,9354485637278) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (9771971/33554432:ℚ) (1415233992392,1415233992413) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (21685309/33554432:ℚ) (5006290314589,5006290314615) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw79,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap9Cap : ℚ := 4*(pw111.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw111 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw112 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_10010000 : Fin 3 → ℚ := ![(2934993/4194304:ℚ), (398011/524288:ℚ), (248079/524288:ℚ)]

private def mixed_10010000 : ℚ := (9159/16384:ℚ)

private def form_10010000 : CornerBilinear := cornerBilinearOf 1 shift_10010000 mixed_10010000

private theorem check_10010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010000) (cross:=mixed_10010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010000) (ps:=profiles) box_10010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt21 pt10 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw34,pw112] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10010001 : RayRectangle := box_1001000.half true true

private def pw113 := cornerPower qLo qHi (4596381/33554432:ℚ) (428201504716,428201504728) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (33152355/33554432:ℚ) (9810743406159,9810743406163) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (8790685/33554432:ℚ) (1196697115844,1196697115864) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (20569443/33554432:ℚ) (4604177985907,4604177985934) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw117.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw117 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_10010001 : Fin 3 → ℚ := ![(2477039/4194304:ℚ), (6347651/8388608:ℚ), (67151/131072:ℚ)]

private def mixed_10010001 : ℚ := (302249/131072:ℚ)

private def form_10010001 : CornerBilinear := cornerBilinearOf 1 shift_10010001 mixed_10010001

private theorem check_10010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010001) (cross:=mixed_10010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010001) (ps:=profiles) box_10010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt16 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw81,pw60,pw118] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_split box_1001000 true check_10010000 check_10010001

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw119 := cornerPower qLo qHi (7664203/33554432:ℚ) (962921011395,962921011413) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (34278837/33554432:ℚ) (10344331007305,10344331007310) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (17501621/33554432:ℚ) (3564315075767,3564315075795) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw119,pw120,pw119,pw121]⟩

private def shift_1001001 : Fin 3 → ℚ := ![(2530209/2097152:ℚ), (16114771/16777216:ℚ), (-2345053/2097152:ℚ)]

private def mixed_1001001 : ℚ := (-1374383/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 1 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw80,pw16,pw18] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def pw122 := cornerPower qLo qHi (3696553/33554432:ℚ) (303165997489,303165997499) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (29857879/33554432:ℚ) (8311066634813,8311066634827) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (7890857/33554432:ℚ) (1008444052855,1008444052874) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (25663575/33554432:ℚ) (6538204164919,6538204164940) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw43,pw7,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (4497835/33554432:ℚ) (413742112667,413742112679) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (31153749/33554432:ℚ) (8889994299880,8889994299890) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (6594987/33554432:ℚ) (758869358538,758869358554) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (24862293/33554432:ℚ) (6217618559417,6217618559439) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw43,pw79,![pw126,pw127,pw128,pw129]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw31.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101000 : Fin 3 → ℚ := ![(147769/262144:ℚ), (12165663/16777216:ℚ), (72487/524288:ℚ)]

private def mixed_100101000 : ℚ := (-6395/8192:ℚ)

private def form_100101000 : CornerBilinear := cornerBilinearOf 1 shift_100101000 mixed_100101000

private theorem check_100101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101000) (cross:=mixed_100101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101000) (ps:=profiles) box_100101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt22 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw47,pw102,pw55] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_100101001 : RayRectangle := box_10010100.half true true

private def pw130 := cornerPower qLo qHi (2680331/16777216:ℚ) (546421142199,546421142213) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (16194037/16777216:ℚ) (9454692698621,9454692698628) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (11999733/16777216:ℚ) (5879107234691,5879107234715) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw130,pw131,pw130,pw132]⟩

private def shift_100101001 : Fin 3 → ℚ := ![(826793/2097152:ℚ), (11871849/16777216:ℚ), (109697/262144:ℚ)]

private def mixed_100101001 : ℚ := (253039/131072:ℚ)

private def form_100101001 : CornerBilinear := cornerBilinearOf 1 shift_100101001 mixed_100101001

private theorem check_100101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101001) (cross:=mixed_100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101001) (ps:=profiles) box_100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw32,pw17,pw46] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_10010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def pw133 := cornerPower qLo qHi (2870957/16777216:ℚ) (609284339634,609284339648) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (14954835/16777216:ℚ) (8333927429440,8333927429453) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1822381/16777216:ℚ) (296461441336,296461441346) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (13906259/16777216:ℚ) (7426947753027,7426947753045) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw7,pw79,![pw133,pw134,pw135,pw136]⟩

private def gap12Cap : ℚ := 4*(pw79.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw79 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010 : Fin 3 → ℚ := ![(985139/2097152:ℚ), (5984325/8388608:ℚ), (28807/262144:ℚ)]

private def mixed_100101010 : ℚ := (-66033/65536:ℚ)

private def form_100101010 : CornerBilinear := cornerBilinearOf 1 shift_100101010 mixed_100101010

private theorem check_100101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010) (cross:=mixed_100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010) (ps:=profiles) box_100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt11 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw59,pw44,pw71] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_100101011 : RayRectangle := box_10010101.half true true

private def pw137 := cornerPower qLo qHi (211149/1048576:ℚ) (788585610688,788585610705) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (968499/1048576:ℚ) (8816934737350,8816934737360) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (80077/1048576:ℚ) (169609776438,169609776445) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (837427/1048576:ℚ) (7002026169935,7002026169955) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw7,pw43,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_100101011 : Fin 3 → ℚ := ![(251275/524288:ℚ), (3012539/4194304:ℚ), (16861/524288:ℚ)]

private def mixed_100101011 : ℚ := (-152027/131072:ℚ)

private def form_100101011 : CornerBilinear := cornerBilinearOf 1 shift_100101011 mixed_100101011

private theorem check_100101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011) (cross:=mixed_100101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011) (ps:=profiles) box_100101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw47,pw141,pw101] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_10010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw142 := cornerPower qLo qHi (2183351/8388608:ℚ) (1184361470487,1184361470507) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (8302409/8388608:ℚ) (9837623852732,9837623852736) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (1134775/8388608:ℚ) (419774502225,419774502237) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (5156681/8388608:ℚ) (4624516190129,4624516190156) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(1637791/2097152:ℚ), (14329935/16777216:ℚ), (-790255/1048576:ℚ)]

private def mixed_10010110 : ℚ := (-38115/32768:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 1 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw81,pw99,pw146] (by decide +kernel) (gx:=gap11Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def box_1001011100 : RayRectangle := box_100101110.half true false

private def pw147 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (6751451/33554432:ℚ) (787602289235,787602289252) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (33094437/33554432:ℚ) (9783591641653,9783591641658) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (4654299/33554432:ℚ) (436784909536,436784909548) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (22608677/33554432:ℚ) (5348339453403,5348339453428) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw43,pw147,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (1503967/8388608:ℚ) (655997548192,655997548207) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (7933217/8388608:ℚ) (9153340352832,9153340352841) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (979679/8388608:ℚ) (332547970096,332547970107) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (6360353/8388608:ℚ) (6448723393001,6448723393023) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw79,pw43,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (1755715/8388608:ℚ) (838371680778,838371680795) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (8205757/8388608:ℚ) (9656726474658,9656726474664) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (707139/8388608:ℚ) (198361270573,198361270582) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (6108605/8388608:ℚ) (6048877816979,6048877817002) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw79,pw147,![pw156,pw157,pw158,pw159]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw117.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw117 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw31.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011100 : Fin 3 → ℚ := ![(-23389/65536:ℚ), (2838133/4194304:ℚ), (425381/1048576:ℚ)]

private def mixed_1001011100 : ℚ := (383797/65536:ℚ)

private def form_1001011100 : CornerBilinear := cornerBilinearOf 1 shift_1001011100 mixed_1001011100

private theorem check_1001011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011100) (cross:=mixed_1001011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011100) (ps:=profiles) box_1001011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw32,pw90,pw55] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1001011101 : RayRectangle := box_100101110.half true true

private def pw160 := cornerPower qLo qHi (8763273/33554432:ℚ) (1190787968856,1190787968876) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (33179767/33554432:ℚ) (9823603740272,9823603740276) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (2471817/33554432:ℚ) (160198984009,160198984017) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (22694007/33554432:ℚ) (5380368458562,5380368458587) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw79,pw15,![pw160,pw161,pw162,pw163]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw90.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001011101 : Fin 3 → ℚ := ![(52547/1048576:ℚ), (6989783/8388608:ℚ), (-450297/1048576:ℚ)]

private def mixed_1001011101 : ℚ := (60385/16384:ℚ)

private def form_1001011101 : CornerBilinear := cornerBilinearOf 1 shift_1001011101 mixed_1001011101

private theorem check_1001011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011101) (cross:=mixed_1001011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011101) (ps:=profiles) box_1001011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt30 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw32,pw58,pw46] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_100101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 true check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def pw164 := cornerPower qLo qHi (7869553/33554432:ℚ) (1004132193602,1004132193620) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (31976335/33554432:ℚ) (9264898638292,9264898638300) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1578097/33554432:ℚ) (78664377776,78664377782) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (25684879/33554432:ℚ) (6546808689676,6546808689698) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw7,pw147,![pw164,pw165,pw166,pw167]⟩

private def gap16Cap : ℚ := 4*(pw111.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw111 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw168 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_1001011110 : Fin 3 → ℚ := ![(259631/524288:ℚ), (6123009/8388608:ℚ), (-64209/1048576:ℚ)]

private def mixed_1001011110 : ℚ := (-105793/65536:ℚ)

private def form_1001011110 : CornerBilinear := cornerBilinearOf 1 shift_1001011110 mixed_1001011110

private theorem check_1001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011110) (cross:=mixed_1001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011110) (ps:=profiles) box_1001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt29 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw32,pw31,pw168] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def box_10010111110 : RayRectangle := box_1001011111.half false false

private def pw169 := cornerPower qLo qHi (7429115/33554432:ℚ) (916529082984,916529083002) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (32416773/33554432:ℚ) (9467974609967,9467974609973) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (2186235/33554432:ℚ) (131871332242,131871332249) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (25076741/33554432:ℚ) (6302833713778,6302833713801) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw111,pw147,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (4456023/16777216:ℚ) (1222988075979,1222988075999) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (16515497/16777216:ℚ) (9753881660048,9753881660053) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (786007/16777216:ℚ) (78184322708,78184322714) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (11796905/16777216:ℚ) (5722385487325,5722385487349) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw111,pw15,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw178 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw178.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111110 : Fin 3 → ℚ := ![(-654413/524288:ℚ), (12618193/16777216:ℚ), (-176873/1048576:ℚ)]

private def mixed_10010111110 : ℚ := (128741/16384:ℚ)

private def form_10010111110 : CornerBilinear := cornerBilinearOf 1 shift_10010111110 mixed_10010111110

private theorem check_10010111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111110) (cross:=mixed_10010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111110) (ps:=profiles) box_10010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw32,pw45,pw46] (by decide +kernel) (gx:=gap17Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_10010111111 : RayRectangle := box_1001011111.half false true

private def pw179 := cornerPower qLo qHi (4556875/16777216:ℚ) (1267148663062,1267148663082) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (16414645/16777216:ℚ) (9659646640887,9659646640892) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (362571/16777216:ℚ) (22936091925,22936091929) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (12220341/16777216:ℚ) (6051334999306,6051334999330) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw179,pw180,pw181,pw182]⟩

private def gap18Cap : ℚ := 4*(pw177.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111111 : Fin 3 → ℚ := ![(-19761/16384:ℚ), (6320127/8388608:ℚ), (-195621/1048576:ℚ)]

private def mixed_10010111111 : ℚ := (119367/16384:ℚ)

private def form_10010111111 : CornerBilinear := cornerBilinearOf 1 shift_10010111111 mixed_10010111111

private theorem check_10010111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111111) (cross:=mixed_10010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111111) (ps:=profiles) box_10010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt35 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw32,pw45,pw55] (by decide +kernel) (gx:=gap18Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_split box_1001011111 false check_10010111110 check_10010111111

private theorem check_100101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 true check_1001011110 check_1001011111

private theorem check_10010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw183 := cornerPower qLo qHi (11792807/33554432:ℚ) (1906411719601,1906411719625) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (38538841/33554432:ℚ) (12454707315496,12454707315517) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (3404199/33554432:ℚ) (266052513203,266052513212) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (13373017/33554432:ℚ) (2326885414218,2326885414243) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw188 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw189 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(3156269/4194304:ℚ), (6101791/8388608:ℚ), (-778917/4194304:ℚ)]

private def mixed_100110 : ℚ := (-844617/1048576:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt24 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw187,pw188,pw189,pw60] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw190 := cornerPower qLo qHi (6812775/16777216:ℚ) (2396912912679,2396912912705) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (18353049/16777216:ℚ) (11529090230385,11529090230399) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (521319/16777216:ℚ) (40783512960,40783512965) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (7867289/16777216:ℚ) (3011023105208,3011023105235) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_1001110 : Fin 3 → ℚ := ![(1791493/2097152:ℚ), (12630299/16777216:ℚ), (-182673/524288:ℚ)]

private def mixed_1001110 : ℚ := (-381771/262144:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 1 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt39 pt30 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw194,pw44,pw18] (by decide +kernel) (gx:=gap11Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw195 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (11128855/33554432:ℚ) (1739115445760,1739115445784) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (35008489/33554432:ℚ) (10695485838264,10695485838272) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (2740247/33554432:ℚ) (188635710162,188635710170) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (18231273/33554432:ℚ) (3802693240032,3802693240059) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw43,pw195,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (6010777/16777216:ℚ) (1965353642452,1965353642476) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (17057895/16777216:ℚ) (10266455097982,10266455097987) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (767897/16777216:ℚ) (75348463559,75348463564) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (9717863/16777216:ℚ) (4208501940805,4208501940833) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw79,pw195,![pw200,pw201,pw202,pw203]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw204 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_100111100 : Fin 3 → ℚ := ![(2744367/1048576:ℚ), (2028287/2097152:ℚ), (-2023959/2097152:ℚ)]

private def mixed_100111100 : ℚ := (-431415/65536:ℚ)

private def form_100111100 : CornerBilinear := cornerBilinearOf 1 shift_100111100 mixed_100111100

private theorem check_100111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111100) (cross:=mixed_100111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111100) (ps:=profiles) box_100111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt41 pt34 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw187,pw204,pw58,pw112] (by decide +kernel) (gx:=gap13Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def box_1001111010 : RayRectangle := box_100111101.half false false

private def pw205 := cornerPower qLo qHi (12526665/33554432:ℚ) (2097836694134,2097836694159) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (33610679/33554432:ℚ) (10026581610482,10026581610485) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (992329/33554432:ℚ) (37708826728,37708826732) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (19979191/33554432:ℚ) (4396538039599,4396538039627) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw111,pw195,![pw205,pw206,pw207,pw208]⟩

private def shift_1001111010 : Fin 3 → ℚ := ![(1088191/524288:ℚ), (15658311/16777216:ℚ), (-1873805/2097152:ℚ)]

private def mixed_1001111010 : ℚ := (-178169/32768:ℚ)

private def form_1001111010 : CornerBilinear := cornerBilinearOf 1 shift_1001111010 mixed_1001111010

private theorem check_1001111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001111010) (cross:=mixed_1001111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001111010) (ps:=profiles) box_1001111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt42 pt37 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw187,pw81,pw45,pw146] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1001111011 : RayRectangle := box_100111101.half false true

private def box_10011110110 : RayRectangle := box_1001111011.half true false

private def pw209 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (10866197/33554432:ℚ) (1674509977219,1674509977242) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (33173995/33554432:ℚ) (9820895290914,9820895290918) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (1429013/33554432:ℚ) (67215613564,67215613569) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (21639659/33554432:ℚ) (4989596997946,4989596997972) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw111,pw209,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (10926789/33554432:ℚ) (1689333506912,1689333506935) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (33113403/33554432:ℚ) (9792479780722,9792479780726) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (441029/33554432:ℚ) (10428873448,10428873451) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (22627643/33554432:ℚ) (5355452326885,5355452326910) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw7,pw209,![pw214,pw215,pw216,pw217]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw44.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011110110 : Fin 3 → ℚ := ![(-30233/65536:ℚ), (7457811/8388608:ℚ), (-764463/1048576:ℚ)]

private def mixed_10011110110 : ℚ := (17639/4096:ℚ)

private def form_10011110110 : CornerBilinear := cornerBilinearOf 1 shift_10011110110 mixed_10011110110

private theorem check_10011110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011110110) (cross:=mixed_10011110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011110110) (ps:=profiles) box_10011110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt44 pt38 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw32,pw117,pw46] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_10011110111 : RayRectangle := box_1001111011.half true true

private def pw218 := cornerPower qLo qHi (12977713/33554432:ℚ) (2218814445370,2218814445395) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (33159631/33554432:ℚ) (9814156333881,9814156333885) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (394801/33554432:ℚ) (8750206224,8750206228) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (20576719/33554432:ℚ) (4606759569436,4606759569463) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw7,pw195,![pw218,pw219,pw220,pw221]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw17.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011110111 : Fin 3 → ℚ := ![(301997/65536:ℚ), (16105047/16777216:ℚ), (-250587/262144:ℚ)]

private def mixed_10011110111 : ℚ := (-48807/4096:ℚ)

private def form_10011110111 : CornerBilinear := cornerBilinearOf 1 shift_10011110111 mixed_10011110111

private theorem check_10011110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011110111) (cross:=mixed_10011110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011110111) (ps:=profiles) box_10011110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt43 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw81,pw117,pw112] (by decide +kernel) (gx:=gap18Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1001111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111011 :=
  adaptiveCornerCheck_split box_1001111011 true check_10011110110 check_10011110111

private theorem check_100111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111101 :=
  adaptiveCornerCheck_split box_100111101 false check_1001111010 check_1001111011

private theorem check_10011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def pw222 := cornerPower qLo qHi (14850345/33554432:ℚ) (2747274898273,2747274898300) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (35481303/33554432:ℚ) (10925336334793,10925336334802) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (170281/33554432:ℚ) (2307654999,2307655002) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (16606935/33554432:ℚ) (3279870611101,3279870611128) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw79,pw3,![pw222,pw223,pw224,pw225]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw187.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw187 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw226 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_100111110 : Fin 3 → ℚ := ![(1152165/1048576:ℚ), (1668203/2097152:ℚ), (-1063735/2097152:ℚ)]

private def mixed_100111110 : ℚ := (-5189/2048:ℚ)

private def form_100111110 : CornerBilinear := cornerBilinearOf 1 shift_100111110 mixed_100111110

private theorem check_100111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111110) (cross:=mixed_100111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111110) (ps:=profiles) box_100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt40 pt42 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw20,pw45,pw226] (by decide +kernel) (gx:=gap13Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_100111111 : RayRectangle := box_10011111.half false true

private def pw227 := cornerPower qLo qHi (4115063/8388608:ℚ) (3234073168980,3234073169008) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (8467849/8388608:ℚ) (10150132846341,10150132846345) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (79241/8388608:ℚ) (6178216190,6178216193) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (4273545/8388608:ℚ) (3433696594003,3433696594030) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw227,pw228,pw229,pw230]⟩

private def shift_100111111 : Fin 3 → ℚ := ![(2053661/1048576:ℚ), (890445/1048576:ℚ), (-1385387/2097152:ℚ)]

private def mixed_100111111 : ℚ := (-163437/32768:ℚ)

private def form_100111111 : CornerBilinear := cornerBilinearOf 1 shift_100111111 mixed_100111111

private theorem check_100111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111111) (cross:=mixed_100111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111111) (ps:=profiles) box_100111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw204,pw117,pw18] (by decide +kernel) (gx:=gap16Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_10011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_split box_10011111 false check_100111110 check_100111111

private theorem check_1001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw231 := cornerPower qLo qHi (11634709/33554432:ℚ) (1866062472724,1866062472748) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (55474155/33554432:ℚ) (22185130452224,22185130452346) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw231,pw232,pw231,pw231]⟩

private def pw233 := cornerPower qLo qHi (8938735/16777216:ℚ) (3686394229441,3686394229469) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (24615697/16777216:ℚ) (18360476982859,18360476982937) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (550127/16777216:ℚ) (44412826767,44412826771) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw233,pw234,pw235,pw235]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw236 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(7303981/8388608:ℚ), (15438983/16777216:ℚ), (-3002391/8388608:ℚ)]

private def mixed_1010 : ℚ := (-2579067/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt49 pt20 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw236,pw112,pw187] (by decide +kernel) (gx:=gap1Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw237 := cornerPower qLo qHi (5823551/8388608:ℚ) (5607641570826,5607641570851) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (10953665/8388608:ℚ) (15263316104749,15263316104796) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (467905/8388608:ℚ) (103085705384,103085705390) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw237,pw238,pw239,pw239]⟩

private def pw240 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(1039125/1048576:ℚ), (8224001/8388608:ℚ), (-2901127/4194304:ℚ)]

private def mixed_10110 : ℚ := (-2689465/2097152:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 1 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt50 pt39 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw240,pw99,pw92] (by decide +kernel) (gx:=gap3Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw241 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (17027811/33554432:ℚ) (3412590678666,3412590678694) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (41692445/33554432:ℚ) (14108271482395,14108271482430) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (250595/33554432:ℚ) (4257331132,4257331136) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (8138013/33554432:ℚ) (1058963822982,1058963823001) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw15,pw241,![pw242,pw243,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (10974671/16777216:ℚ) (5103245016308,5103245016334) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (18385457/16777216:ℚ) (11561373850001,11561373850015) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (1608241/16777216:ℚ) (243177670352,243177670361) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (5802545/16777216:ℚ) (1858538686725,1858538686749) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw7,pw241,![pw246,pw247,pw248,pw249]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101110 : Fin 3 → ℚ := ![(35031/4194304:ℚ), (1411893/2097152:ℚ), (-647393/2097152:ℚ)]

private def mixed_101110 : ℚ := (-127043/524288:ℚ)

private def form_101110 : CornerBilinear := cornerBilinearOf 1 shift_101110 mixed_101110

private theorem check_101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101110) (cross:=mixed_101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101110) (ps:=profiles) box_101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt52 pt48 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw188,pw31,pw60] (by decide +kernel) (gx:=gap4Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw250 := cornerPower qLo qHi (26891781/33554432:ℚ) (7041043678622,7041043678642) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (40217083/33554432:ℚ) (13325214891159,13325214891188) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (6662651/33554432:ℚ) (771246751767,771246751784) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw250,pw251,pw252,pw252]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw46.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw253 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_101111 : Fin 3 → ℚ := ![(-4699089/4194304:ℚ), (9655191/16777216:ℚ), (-748135/4194304:ℚ)]

private def mixed_101111 : ℚ := (661977/524288:ℚ)

private def form_101111 : CornerBilinear := cornerBilinearOf 1 shift_101111 mixed_101111

private theorem check_101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111) (cross:=mixed_101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111) (ps:=profiles) box_101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt51 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw168,pw253,pw141,pw187] (by decide +kernel) (gx:=gap4Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def pw254 := cornerPower qLo qHi (8570549/33554432:ℚ) (1149548627146,1149548627166) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (24983883/33554432:ℚ) (6265882201648,6265882201671) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (181941/33554432:ℚ) (2563075229,2563075232) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (33372491/33554432:ℚ) (9914195540516,9914195540519) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower qLo qHi (11678613/33554432:ℚ) (1877235543423,1877235543447) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (26070123/33554432:ℚ) (6703124936678,6703124936699) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (904299/33554432:ℚ) (32546168964,32546168969) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (30264427/33554432:ℚ) (8491140847637,8491140847649) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw258,pw259,pw260,pw261]⟩

private def gap26Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000 : Fin 3 → ℚ := ![(432321/4194304:ℚ), (5984325/8388608:ℚ), (74475/1048576:ℚ)]

private def mixed_1100000 : ℚ := (-579931/262144:ℚ)

private def form_1100000 : CornerBilinear := cornerBilinearOf 1 shift_1100000 mixed_1100000

private theorem check_1100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000) (cross:=mixed_1100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000) (ps:=profiles) box_1100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt29 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw187,pw59,pw58,pw32] (by decide +kernel) (gx:=gap26Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def pw262 := cornerPower qLo qHi (1088289/4194304:ℚ) (1178543568636,1178543568656) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (3630303/4194304:ℚ) (7954188141576,7954188141592) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (39713/4194304:ℚ) (6201093251,6201093254) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw262,pw263,pw264,pw263]⟩

private def pw265 := cornerPower qLo qHi (745847/2097152:ℚ) (1942599533446,1942599533470) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (1875593/2097152:ℚ) (8378052911412,8378052911425) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (40585/2097152:ℚ) (19254854344,19254854348) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (1613449/2097152:ℚ) (6599528724093,6599528724114) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw265,pw266,pw267,pw268]⟩

private def shift_11000010 : Fin 3 → ℚ := ![(508933/1048576:ℚ), (6188715/8388608:ℚ), (-129915/1048576:ℚ)]

private def mixed_11000010 : ℚ := (-435129/131072:ℚ)

private def form_11000010 : CornerBilinear := cornerBilinearOf 1 shift_11000010 mixed_11000010

private theorem check_11000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010) (cross:=mixed_11000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010) (ps:=profiles) box_11000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt38 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw187,pw32,pw45,pw71] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw269 := cornerPower qLo qHi (13930283/33554432:ℚ) (2482431323756,2482431323782) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (28012757/33554432:ℚ) (7511875649050,7511875649067) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (2846933/33554432:ℚ) (200407759730,200407759738) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw269,pw270,pw271,pw270]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(-1850719/2097152:ℚ), (15246015/16777216:ℚ), (-1052829/1048576:ℚ)]

private def mixed_11000011 : ℚ := (487785/131072:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 1 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt58 pt56 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw189,pw66,pw45,pw66] (by decide +kernel) (gx:=gap7Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw272 := cornerPower qLo qHi (1614553/4194304:ℚ) (2202229133020,2202229133046) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (2579751/4194304:ℚ) (4628526589226,4628526589253) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (482599/4194304:ℚ) (324790814077,324790814088) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (4676903/4194304:ℚ) (11884099582894,11884099582911) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower qLo qHi (17309141/33554432:ℚ) (3502385080983,3502385081011) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (24633899/33554432:ℚ) (6127333344572,6127333344595) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (7856683/33554432:ℚ) (1001530653452,1001530653470) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (33022507/33554432:ℚ) (9749909777542,9749909777546) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw276,pw277,pw278,pw279]⟩

private def shift_110001 : Fin 3 → ℚ := ![(-151571/4194304:ℚ), (6276271/8388608:ℚ), (-2132447/4194304:ℚ)]

private def mixed_110001 : ℚ := (967017/1048576:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 1 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw101,pw44,pw20] (by decide +kernel) (gx:=gap8Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def box_1100100000 : RayRectangle := box_110010000.half false false

private def box_11001000000 : RayRectangle := box_1100100000.half true false

private def pw280 := cornerPower qLo qHi (1214683/4194304:ℚ) (1402742690483,1402742690505) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (4028197/4194304:ℚ) (9379618432982,9379618432989) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (35035/4194304:ℚ) (5083909882,5083909885) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (3110693/4194304:ℚ) (6226837102333,6226837102356) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw111,pw15,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (11451577/33554432:ℚ) (1819723595319,1819723595343) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (32588615/33554432:ℚ) (9547647019715,9547647019721) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (82759/33554432:ℚ) (735396169,735396172) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (23151431/33554432:ℚ) (5553264282306,5553264282331) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw111,pw209,![pw284,pw285,pw286,pw287]⟩

private def gap27Cap : ℚ := 4*(pw177.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11001000000 : Fin 3 → ℚ := ![(-197565/262144:ℚ), (7457811/8388608:ℚ), (-764463/1048576:ℚ)]

private def mixed_11001000000 : ℚ := (39463/16384:ℚ)

private def form_11001000000 : CornerBilinear := cornerBilinearOf 1 shift_11001000000 mixed_11001000000

private theorem check_11001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000000) (cross:=mixed_11001000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000000) (ps:=profiles) box_11001000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt45 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw32,pw178,pw46] (by decide +kernel) (gx:=gap27Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11001000001 : RayRectangle := box_1100100000.half true true

private def pw288 := cornerPower qLo qHi (3253955/8388608:ℚ) (2229149653865,2229149653890) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (8280381/8388608:ℚ) (9796286479571,9796286479576) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (153917/8388608:ℚ) (17695623397,17695623401) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (5396797/8388608:ℚ) (4970434806429,4970434806455) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw111,pw195,![pw288,pw289,pw290,pw291]⟩

private def shift_11001000001 : Fin 3 → ℚ := ![(-2433905/524288:ℚ), (16105047/16777216:ℚ), (-250587/262144:ℚ)]

private def mixed_11001000001 : ℚ := (486681/32768:ℚ)

private def form_11001000001 : CornerBilinear := cornerBilinearOf 1 shift_11001000001 mixed_11001000001

private theorem check_11001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000001) (cross:=mixed_11001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000001) (ps:=profiles) box_11001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw32,pw178,pw146] (by decide +kernel) (gx:=gap27Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1100100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100100000 :=
  adaptiveCornerCheck_split box_1100100000 true check_11001000000 check_11001000001

private def box_1100100001 : RayRectangle := box_110010000.half false true

private def pw292 := cornerPower qLo qHi (5244207/16777216:ℚ) (1583180483847,1583180483869) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (15727313/16777216:ℚ) (9026459700125,9026459700135) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (1327/16777216:ℚ) (3152993,3152996) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (12581585/16777216:ℚ) (6337298897726,6337298897748) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw79,pw15,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (13541285/33554432:ℚ) (2373461041995,2373461042021) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (32596059/33554432:ℚ) (9551103903823,9551103903829) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (1138779/33554432:ℚ) (46902722011,46902722015) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (22110299/33554432:ℚ) (5162685633605,5162685633631) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw79,pw195,![pw296,pw297,pw298,pw299]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw178.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw178 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100100001 : Fin 3 → ℚ := ![(-23051/16384:ℚ), (932399/1048576:ℚ), (-1446689/2097152:ℚ)]

private def mixed_1100100001 : ℚ := (245485/65536:ℚ)

private def form_1100100001 : CornerBilinear := cornerBilinearOf 1 shift_1100100001 mixed_1100100001

private theorem check_1100100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100001) (cross:=mixed_1100100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100001) (ps:=profiles) box_1100100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw32,pw117,pw46] (by decide +kernel) (gx:=gap28Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_110010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010000 :=
  adaptiveCornerCheck_split box_110010000 false check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw300 := cornerPower qLo qHi (7274615/16777216:ℚ) (2659508885333,2659508885359) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (15794057/16777216:ℚ) (9087249757503,9087249757512) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1113993/16777216:ℚ) (135885098979,135885098986) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (11599753/16777216:ℚ) (5571552542831,5571552542856) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw43,pw195,![pw300,pw301,pw302,pw303]⟩

private def shift_110010001 : Fin 3 → ℚ := ![(-317737/262144:ℚ), (3678517/4194304:ℚ), (-87057/131072:ℚ)]

private def mixed_110010001 : ℚ := (437193/131072:ℚ)

private def form_110010001 : CornerBilinear := cornerBilinearOf 1 shift_110010001 mixed_110010001

private theorem check_110010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010001) (cross:=mixed_110010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010001) (ps:=profiles) box_110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt58 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw189,pw32,pw45,pw55] (by decide +kernel) (gx:=gap10Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def pw304 := cornerPower qLo qHi (17088591/33554432:ℚ) (3431917392193,3431917392221) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (33243057/33554432:ℚ) (9853319973239,9853319973243) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (1785777/33554432:ℚ) (95693038518,95693038524) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (18562993/33554432:ℚ) (3912939601632,3912939601660) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw79,pw3,![pw304,pw305,pw306,pw307]⟩

private def shift_110010010 : Fin 3 → ℚ := ![(679305/1048576:ℚ), (890445/1048576:ℚ), (-1385387/2097152:ℚ)]

private def mixed_110010010 : ℚ := (-64767/131072:ℚ)

private def form_110010010 : CornerBilinear := cornerBilinearOf 1 shift_110010010 mixed_110010010

private theorem check_110010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010010) (cross:=mixed_110010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010010) (ps:=profiles) box_110010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw81,pw117,pw112] (by decide +kernel) (gx:=gap9Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw308 := cornerPower qLo qHi (1081375/2097152:ℚ) (3500095194293,3500095194321) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (2064353/2097152:ℚ) (9753251697524,9753251697529) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (229345/2097152:ℚ) (299659561407,299659561417) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (1277921/2097152:ℚ) (4560721074455,4560721074482) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw308,pw309,pw310,pw311]⟩

private def shift_110010011 : Fin 3 → ℚ := ![(-2342977/1048576:ℚ), (8634701/8388608:ℚ), (-1122345/1048576:ℚ)]

private def mixed_110010011 : ℚ := (99317/16384:ℚ)

private def form_110010011 : CornerBilinear := cornerBilinearOf 1 shift_110010011 mixed_110010011

private theorem check_110010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010011) (cross:=mixed_110010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010011) (ps:=profiles) box_110010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt67 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw32,pw31,pw146] (by decide +kernel) (gx:=gap10Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_11001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw312 := cornerPower qLo qHi (8143233/16777216:ℚ) (3180121858938,3180121858965) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (14925439/16777216:ℚ) (8307978138454,8307978138467) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (2342527/16777216:ℚ) (441368289332,441368289344) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (12828287/16777216:ℚ) (6535377425741,6535377425763) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw195,![pw312,pw313,pw314,pw315]⟩

private def shift_11001010 : Fin 3 → ℚ := ![(-418569/2097152:ℚ), (12590741/16777216:ℚ), (-778021/2097152:ℚ)]

private def mixed_11001010 : ℚ := (259495/262144:ℚ)

private def form_11001010 : CornerBilinear := cornerBilinearOf 1 shift_11001010 mixed_11001010

private theorem check_11001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001010) (cross:=mixed_11001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001010) (ps:=profiles) box_11001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt67 pt59 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw47,pw58,pw101] (by decide +kernel) (gx:=gap7Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw316 := cornerPower qLo qHi (4643219/8388608:ℚ) (3916242008263,3916242008291) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (7939693/8388608:ℚ) (9165186026810,9165186026818) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (1648237/8388608:ℚ) (758497523753,758497523769) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (5842541/8388608:ℚ) (5636651732206,5636651732230) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw316,pw317,pw318,pw319]⟩

private def shift_11001011 : Fin 3 → ℚ := ![(-259791/524288:ℚ), (3405653/4194304:ℚ), (-560989/1048576:ℚ)]

private def mixed_11001011 : ℚ := (58295/32768:ℚ)

private def form_11001011 : CornerBilinear := cornerBilinearOf 1 shift_11001011 mixed_11001011

private theorem check_11001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001011) (cross:=mixed_11001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001011) (ps:=profiles) box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw32,pw141,pw55] (by decide +kernel) (gx:=gap7Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_1100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw320 := cornerPower qLo qHi (167111/262144:ℚ) (4898741708878,4898741708904) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (226105/262144:ℚ) (7910396376882,7910396376897) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (95033/262144:ℚ) (2002450248021,2002450248046) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw320,pw321,pw322,pw321]⟩

private def shift_110011 : Fin 3 → ℚ := ![(7935/131072:ℚ), (5714955/8388608:ℚ), (-1009815/4194304:ℚ)]

private def mixed_110011 : ℚ := (280763/524288:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 1 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt71 pt61 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw47,pw187,pw32] (by decide +kernel) (gx:=gap8Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw323 := cornerPower qLo qHi (22329637/33554432:ℚ) (5244094270508,5244094270534) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (19613403/33554432:ℚ) (4269643311953,4269643311981) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (44779227/33554432:ℚ) (15799310016479,15799310016531) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw323,pw324,pw324,pw325]⟩

private def shift_11010 : Fin 3 → ℚ := ![(791079/2097152:ℚ), (2271271/4194304:ℚ), (-402209/4194304:ℚ)]

private def mixed_11010 : ℚ := (50949/524288:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 1 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt14 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw46,pw226,pw240] (by decide +kernel) (gx:=gap23Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw326 := cornerPower qLo qHi (13241431/16777216:ℚ) (6872103161670,6872103161690) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (11924393/16777216:ℚ) (5820710916384,5820710916408) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (20313001/16777216:ℚ) (13540596073967,13540596073997) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw326,pw327,pw327,pw328]⟩

private def shift_11011 : Fin 3 → ℚ := ![(1720135/4194304:ℚ), (1062185/2097152:ℚ), (185395/4194304:ℚ)]

private def mixed_11011 : ℚ := (-36079/1048576:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 1 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw168,pw71,pw146,pw100] (by decide +kernel) (gx:=gap23Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half false false

private def pw329 := cornerPower qLo qHi (22820677/33554432:ℚ) (5428044640660,5428044640686) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (35899579/33554432:ℚ) (11130173907503,11130173907514) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (4442299/33554432:ℚ) (405674484588,405674484600) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (12830907/33554432:ℚ) (2179164365736,2179164365761) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw79,pw241,![pw329,pw330,pw331,pw332]⟩

private def shift_11100000 : Fin 3 → ℚ := ![(906229/1048576:ℚ), (1411893/2097152:ℚ), (-647393/2097152:ℚ)]

private def mixed_11100000 : ℚ := (-60749/65536:ℚ)

private def form_11100000 : CornerBilinear := cornerBilinearOf 1 shift_11100000 mixed_11100000

private theorem check_11100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100000) (cross:=mixed_11100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100000) (ps:=profiles) box_11100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt53 pt68 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw20,pw58,pw34] (by decide +kernel) (gx:=gap9Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_11100001 : RayRectangle := box_1110000.half false true

private def pw333 := cornerPower qLo qHi (11818413/16777216:ℚ) (5738930210876,5738930210900) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (17541715/16777216:ℚ) (10731796768279,10731796768287) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (2861651/16777216:ℚ) (606157084952,606157084967) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (7055955/16777216:ℚ) (2533926524333,2533926524359) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw43,pw241,![pw333,pw334,pw335,pw336]⟩

private def shift_11100001 : Fin 3 → ℚ := ![(2040647/1048576:ℚ), (5080363/8388608:ℚ), (-467521/2097152:ℚ)]

private def mixed_11100001 : ℚ := (-150685/65536:ℚ)

private def form_11100001 : CornerBilinear := cornerBilinearOf 1 shift_11100001 mixed_11100001

private theorem check_11100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100001) (cross:=mixed_11100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100001) (ps:=profiles) box_11100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt75 pt69 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw80,pw90,pw18] (by decide +kernel) (gx:=gap10Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 false check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def pw337 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (20970375/33554432:ℚ) (4747225905385,4747225905412) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (33555577/33554432:ℚ) (10000540852598,10000540852601) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (4195449/33554432:ℚ) (370530634186,370530634197) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (16778361/33554432:ℚ) (3333693905329,3333693905356) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw43,pw337,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower qLo qHi (21592171/33554432:ℚ) (4972253407765,4972253407791) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (32933781/33554432:ℚ) (9708422121452,9708422121457) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (7767957/33554432:ℚ) (983663482221,983663482240) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (20350869/33554432:ℚ) (4526875546545,4526875546572) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw15,pw337,![pw342,pw343,pw344,pw345]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11100010 : Fin 3 → ℚ := ![(-442511/524288:ℚ), (2251989/2097152:ℚ), (-2220303/2097152:ℚ)]

private def mixed_11100010 : ℚ := (81135/32768:ℚ)

private def form_11100010 : CornerBilinear := cornerBilinearOf 1 shift_11100010 mixed_11100010

private theorem check_11100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100010) (cross:=mixed_11100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100010) (ps:=profiles) box_11100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt77 pt71 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw81,pw44,pw146] (by decide +kernel) (gx:=gap7Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw346 := cornerPower qLo qHi (12533493/16777216:ℚ) (6298948082360,6298948082383) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (16826635/16777216:ℚ) (10046726891933,10046726891936) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (4243723/16777216:ℚ) (1131932139353,1131932139373) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (8438027/16777216:ℚ) (3364511376676,3364511376703) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw15,pw241,![pw346,pw347,pw348,pw349]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw18.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11100011 : Fin 3 → ℚ := ![(689647/262144:ℚ), (178721/524288:ℚ), (239065/2097152:ℚ)]

private def mixed_11100011 : ℚ := (-202091/65536:ℚ)

private def form_11100011 : CornerBilinear := cornerBilinearOf 1 shift_11100011 mixed_11100011

private theorem check_11100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100011) (cross:=mixed_11100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100011) (ps:=profiles) box_11100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt76 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw204,pw99,pw18] (by decide +kernel) (gx:=gap7Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw350 := cornerPower qLo qHi (28415301/33554432:ℚ) (7683683414086,7683683414103) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (38693563/33554432:ℚ) (12534051539392,12534051539414) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (9333435/33554432:ℚ) (1315900492770,1315900492791) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw43,pw0,![pw350,pw351,pw352,pw352]⟩

private def pw353 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1110010 : Fin 3 → ℚ := ![(-5139/131072:ℚ), (9655191/16777216:ℚ), (-748135/4194304:ℚ)]

private def mixed_1110010 : ℚ := (40991/131072:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 1 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt76 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw353,pw99,pw189] (by decide +kernel) (gx:=gap6Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw354 := cornerPower qLo qHi (29829769/33554432:ℚ) (8298668452205,8298668452219) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (37279095/33554432:ℚ) (11815641466199,11815641466215) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (12113271/33554432:ℚ) (1989172226367,1989172226392) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw354,pw355,pw356,pw356]⟩

private def shift_1110011 : Fin 3 → ℚ := ![(154979/524288:ℚ), (8953051/16777216:ℚ), (-599863/4194304:ℚ)]

private def mixed_1110011 : ℚ := (3923/131072:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 1 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt80 pt79 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw194,pw187,pw60] (by decide +kernel) (gx:=gap7Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def box_11101000 : RayRectangle := box_1110100.half false false

private def pw357 := cornerPower qLo qHi (20032509/33554432:ℚ) (4415148816558,4415148816585) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (30299139/33554432:ℚ) (8506581934287,8506581934299) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (9327619/33554432:ℚ) (1314601084085,1314601084106) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (26104835/33554432:ℚ) (6717276418825,6717276418846) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw195,pw3,![pw357,pw358,pw359,pw360]⟩

private def pw361 := cornerPower qLo qHi (2778651/4194304:ℚ) (5206761095155,5206761095181) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (4037093/4194304:ℚ) (9412470944865,9412470944871) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (1415653/4194304:ℚ) (1788003190122,1788003190146) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (2988517/4194304:ℚ) (5843686436638,5843686436662) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw195,pw337,![pw361,pw362,pw363,pw364]⟩

private def shift_11101000 : Fin 3 → ℚ := ![(-2652865/2097152:ℚ), (9890777/8388608:ℚ), (-2567335/2097152:ℚ)]

private def mixed_11101000 : ℚ := (205649/65536:ℚ)

private def form_11101000 : CornerBilinear := cornerBilinearOf 1 shift_11101000 mixed_11101000

private theorem check_11101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101000) (cross:=mixed_11101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101000) (ps:=profiles) box_11101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt78 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw32,pw102,pw55] (by decide +kernel) (gx:=gap19Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_11101001 : RayRectangle := box_1110100.half false true

private def pw365 := cornerPower qLo qHi (2944761/4194304:ℚ) (5708659569655,5708659569680) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (3870983/4194304:ℚ) (8806068535520,8806068535530) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (1773831/4194304:ℚ) (2556371503038,2556371503064) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (3346695/4194304:ℚ) (6992046397962,6992046397982) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw3,pw337,![pw365,pw366,pw367,pw368]⟩

private def shift_11101001 : Fin 3 → ℚ := ![(624177/2097152:ℚ), (2487607/4194304:ℚ), (-46501/524288:ℚ)]

private def mixed_11101001 : ℚ := (28819/262144:ℚ)

private def form_11101001 : CornerBilinear := cornerBilinearOf 1 shift_11101001 mixed_11101001

private theorem check_11101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001) (cross:=mixed_11101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001) (ps:=profiles) box_11101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt83 pt72 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw47,pw189,pw71] (by decide +kernel) (gx:=gap22Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_1110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 false check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def pw369 := cornerPower qLo qHi (25174095/33554432:ℚ) (6341660383084,6341660383106) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (33546161/33554432:ℚ) (9996093428223,9996093428226) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (12574641/33554432:ℚ) (2110585373509,2110585373534) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (20963249/33554432:ℚ) (4744669349189,4744669349216) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw195,pw241,![pw369,pw370,pw371,pw372]⟩

private def shift_11101010 : Fin 3 → ℚ := ![(-1189525/2097152:ℚ), (9566237/8388608:ℚ), (-2437519/2097152:ℚ)]

private def mixed_11101010 : ℚ := (66241/32768:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 1 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt79 pt83 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw81,pw187,pw146] (by decide +kernel) (gx:=gap19Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half false true

private def pw373 := cornerPower qLo qHi (25945447/33554432:ℚ) (6652387585424,6652387585445) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (32774809/33554432:ℚ) (9634251366236,9634251366241) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (15997593/33554432:ℚ) (3091185696693,3091185696721) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (24386201/33554432:ℚ) (6029969226335,6029969226359) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw3,pw241,![pw373,pw374,pw375,pw376]⟩

private def shift_11101011 : Fin 3 → ℚ := ![(-252421/262144:ℚ), (21622003/16777216:ℚ), (-2520319/2097152:ℚ)]

private def mixed_11101011 : ℚ := (69691/32768:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 1 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt85 pt84 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw32,pw16,pw168] (by decide +kernel) (gx:=gap22Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def pw377 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (27499059/33554432:ℚ) (7294716663068,7294716663087) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (35415501/33554432:ℚ) (10893239837134,10893239837143) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (10249677/33554432:ℚ) (1526445736131,1526445736154) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (14443981/33554432:ℚ) (2629080589825,2629080589852) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw15,pw377,![pw378,pw379,pw380,pw381]⟩

private def pw382 := cornerPower qLo qHi (14427899/16777216:ℚ) (7873327647014,7873327647030) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (17029381/16777216:ℚ) (10239268192386,10239268192390) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (6543621/16777216:ℚ) (2248568106534,2248568106560) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (8640773/16777216:ℚ) (3493539320600,3493539320628) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw195,pw377,![pw382,pw383,pw384,pw385]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw46.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101100 : Fin 3 → ℚ := ![(9487823/2097152:ℚ), (-4239337/8388608:ℚ), (2164339/2097152:ℚ)]

private def mixed_11101100 : ℚ := (-624815/131072:ℚ)

private def form_11101100 : CornerBilinear := cornerBilinearOf 1 shift_11101100 mixed_11101100

private theorem check_11101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101100) (cross:=mixed_11101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101100) (ps:=profiles) box_11101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt87 pt85 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw204,pw92,pw18] (by decide +kernel) (gx:=gap19Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_11101101 : RayRectangle := box_1110110.half false true

private def pw386 := cornerPower qLo qHi (7310981/8388608:ℚ) (8041835050861,8041835050876) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (8417659/8388608:ℚ) (10054945185537,10054945185541) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (4223355/8388608:ℚ) (3370000469252,3370000469280) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (5271931/8388608:ℚ) (4789399611821,4789399611848) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw3,pw377,![pw386,pw387,pw388,pw389]⟩

private def shift_11101101 : Fin 3 → ℚ := ![(-243389/524288:ℚ), (22905463/16777216:ℚ), (-2734229/2097152:ℚ)]

private def mixed_11101101 : ℚ := (191613/131072:ℚ)

private def form_11101101 : CornerBilinear := cornerBilinearOf 1 shift_11101101 mixed_11101101

private theorem check_11101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101101) (cross:=mixed_11101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101101) (ps:=profiles) box_11101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt88 pt86 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw81,pw60,pw46] (by decide +kernel) (gx:=gap22Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw390 := cornerPower qLo qHi (16211959/16777216:ℚ) (9471282389265,9471282389272) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (17342473/16777216:ℚ) (10539242638701,10539242638707) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (8953865/16777216:ℚ) (3696288836108,3696288836136) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw390,pw391,pw392,pw392]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw71.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110111 : Fin 3 → ℚ := ![(8394427/4194304:ℚ), (348251/4194304:ℚ), (307863/1048576:ℚ)]

private def mixed_1110111 : ℚ := (-212321/131072:ℚ)

private def form_1110111 : CornerBilinear := cornerBilinearOf 1 shift_1110111 mixed_1110111

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111) (cross:=mixed_1110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111) (ps:=profiles) box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt81 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw20,pw34,pw118] (by decide +kernel) (gx:=gap8Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw393 := cornerPower qLo qHi (3015429/4194304:ℚ) (5927311619035,5927311619059) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (3276027/4194304:ℚ) (6759488276130,6759488276151) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (2227451/4194304:ℚ) (3667501415314,3667501415341) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (4324603/4194304:ℚ) (10496834543731,10496834543737) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw241,pw3,![pw393,pw394,pw395,pw396]⟩

private def pw397 := cornerPower qLo qHi (28250439/33554432:ℚ) (7613146157237,7613146157254) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (30469817/33554432:ℚ) (8582655842306,8582655842318) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (22081209/33554432:ℚ) (5151924039837,5151924039863) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw241,pw241,![pw397,pw398,pw399,pw398]⟩

private def shift_111100 : Fin 3 → ℚ := ![(75577/524288:ℚ), (5838431/8388608:ℚ), (-1217399/4194304:ℚ)]

private def mixed_111100 : ℚ := (53529/131072:ℚ)

private def form_111100 : CornerBilinear := cornerBilinearOf 1 shift_111100 mixed_111100

private theorem check_111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100) (cross:=mixed_111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100) (ps:=profiles) box_111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt86 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw32,pw112,pw81] (by decide +kernel) (gx:=gap24Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_111101 : RayRectangle := box_11110.half false true

private def pw400 := cornerPower qLo qHi (15302889/16777216:ℚ) (8643434523386,8643434523398) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (14057239/16777216:ℚ) (7555155217676,7555155217693) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (18251543/16777216:ℚ) (11428189599950,11428189599964) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw0,pw241,![pw400,pw401,pw401,pw402]⟩

private def shift_111101 : Fin 3 → ℚ := ![(456673/1048576:ℚ), (4005317/8388608:ℚ), (3439/262144:ℚ)]

private def mixed_111101 : ℚ := (4091/1048576:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 1 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt92 pt74 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw59,pw101,pw353] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw403 := cornerPower qLo qHi (26965227/33554432:ℚ) (7071547290358,7071547290378) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (31755029/33554432:ℚ) (9163474035995,9163474036003) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (19172117/33554432:ℚ) (4118391217856,4118391217883) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (27560725/33554432:ℚ) (7320660847904,7320660847922) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw337,pw241,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower qLo qHi (29567513/33554432:ℚ) (8183327538102,8183327538116) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (33347047/33554432:ℚ) (9902217759530,9902217759533) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (20764135/33554432:ℚ) (4673440098003,4673440098030) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (24958439/33554432:ℚ) (6255771128155,6255771128178) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw337,pw377,![pw407,pw408,pw409,pw410]⟩

private def shift_11111000 : Fin 3 → ℚ := ![(-1549887/1048576:ℚ), (31410335/16777216:ℚ), (-3986089/2097152:ℚ)]

private def mixed_11111000 : ℚ := (696191/262144:ℚ)

private def form_11111000 : CornerBilinear := cornerBilinearOf 1 shift_11111000 mixed_11111000

private theorem check_11111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111000) (cross:=mixed_11111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111000) (ps:=profiles) box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt89 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw81,pw18,pw101] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw411 := cornerPower qLo qHi (7574559/8388608:ℚ) (8506180117795,8506180117807) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (8154081/8388608:ℚ) (9560517011582,9560517011588) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (6056929/8388608:ℚ) (5967975027229,5967975027253) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (7105505/8388608:ℚ) (7686563270719,7686563270735) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw241,pw377,![pw411,pw412,pw413,pw414]⟩

private def shift_11111001 : Fin 3 → ℚ := ![(-1257497/1048576:ℚ), (28486435/16777216:ℚ), (-3277579/2097152:ℚ)]

private def mixed_11111001 : ℚ := (554489/262144:ℚ)

private def form_11111001 : CornerBilinear := cornerBilinearOf 1 shift_11111001 mixed_11111001

private theorem check_11111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111001) (cross:=mixed_11111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111001) (ps:=profiles) box_11111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt95 pt92 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw32,pw46,pw59] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_1111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw415 := cornerPower qLo qHi (8359725/8388608:ℚ) (9945482791928,9945482791932) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (8417491/8388608:ℚ) (10054627121830,10054627121833) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (6320339/8388608:ℚ) (6384539961546,6384539961568) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw241,pw0,![pw415,pw416,pw417,pw417]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(1432341/2097152:ℚ), (6226247/8388608:ℚ), (-580751/1048576:ℚ)]

private def mixed_1111101 : ℚ := (19665/262144:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 1 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt90 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw204,pw55,pw71] (by decide +kernel) (gx:=gap24Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw418 := cornerPower qLo qHi (16328435/16777216:ℚ) (9579360930311,9579360930316) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (15128845/16777216:ℚ) (8488145199157,8488145199170) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (17225997/16777216:ℚ) (10427273312474,10427273312480) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw0,pw377,![pw418,pw419,pw419,pw420]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(1858735/4194304:ℚ), (3910133/8388608:ℚ), (7405/262144:ℚ)]

private def mixed_1111110 : ℚ := (-3295/524288:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 1 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt96 pt93 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw32,pw66,pw80] (by decide +kernel) (gx:=gap25Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw421 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (31672279/33554432:ℚ) (9125655615994,9125655616002) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (33339433/33554432:ℚ) (9898634502591,9898634502595) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (24950825/33554432:ℚ) (6252746607588,6252746607611) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (27047977/33554432:ℚ) (7105973311200,7105973311219) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw241,pw421,![pw422,pw423,pw424,pw425]⟩

private def pw426 := cornerPower qLo qHi (7873963/8388608:ℚ) (9045217829759,9045217829768) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (7854677/8388608:ℚ) (9010128467506,9010128467515) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (6806101/8388608:ℚ) (7179577042109,7179577042128) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw377,pw377,![pw426,pw427,pw428,pw427]⟩

private def pw429 := cornerPower qLo qHi (32517297/33554432:ℚ) (9514551405648,9514551405654) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (32494415/33554432:ℚ) (9503941843780,9503941843786) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (28300111/33554432:ℚ) (7634373363227,7634373363244) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (30397263/33554432:ℚ) (8550286823493,8550286823505) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw377,pw421,![pw429,pw430,pw431,pw432]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw71.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111100 : Fin 3 → ℚ := ![(-1009209/524288:ℚ), (21259755/8388608:ℚ), (-2441055/1048576:ℚ)]

private def mixed_111111100 : ℚ := (176299/65536:ℚ)

private def form_111111100 : CornerBilinear := cornerBilinearOf 1 shift_111111100 mixed_111111100

private theorem check_111111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111100) (cross:=mixed_111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111100) (ps:=profiles) box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt99 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw32,pw101,pw59] (by decide +kernel) (gx:=gap31Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw433 := cornerPower qLo qHi (527109/524288:ℚ) (10085415085434,10085415085437) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (521467/524288:ℚ) (9914853334005,9914853334009) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (455931/524288:ℚ) (8013810418629,8013810418644) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw377,pw0,![pw433,pw434,pw435,pw435]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw59.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111101 : Fin 3 → ℚ := ![(-1745499/524288:ℚ), (16519785/4194304:ℚ), (-4011697/1048576:ℚ)]

private def mixed_111111101 : ℚ := (274471/65536:ℚ)

private def form_111111101 : CornerBilinear := cornerBilinearOf 1 shift_111111101 mixed_111111101

private theorem check_111111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111101) (cross:=mixed_111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111101) (ps:=profiles) box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt97 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw81,pw71,pw66] (by decide +kernel) (gx:=gap31Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_11111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def pw436 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw436,pw437,pw437,pw437]⟩

private def shift_11111111 : Fin 3 → ℚ := ![(-106555/524288:ℚ), (4654709/4194304:ℚ), (-752163/1048576:ℚ)]

private def mixed_11111111 : ℚ := (97311/131072:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 1 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt102 pt98 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw204,pw32,pw47,pw81] (by decide +kernel) (gx:=gap32Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_1111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (1/4:ℚ), (1/4:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (13/50:ℚ), (13/50:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (229/800:ℚ), (171/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (229/800:ℚ), (187/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (1/4:ℚ), (1/4:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (31/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (171/800:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(6843213/25000000:ℚ), (276492217/1000000000:ℚ), (449779263/1000000000:ℚ)], ![(266621683/1000000000:ℚ), (133182737/500000000:ℚ), (467012843/1000000000:ℚ)], ![(29765151/125000000:ℚ), (154102443/500000000:ℚ), (226836953/500000000:ℚ)], ![(30064509/125000000:ℚ), (292002093/1000000000:ℚ), (93496367/200000000:ℚ)], ![(33239959/125000000:ℚ), (26586919/100000000:ℚ), (234105569/500000000:ℚ)], ![(128303961/500000000:ℚ), (256850763/1000000000:ℚ), (97308263/200000000:ℚ)], ![(110195389/500000000:ℚ), (311386867/1000000000:ℚ), (93644471/200000000:ℚ)], ![(221066093/1000000000:ℚ), (292458301/1000000000:ℚ), (243237803/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip11010Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip111000Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)],![(5563323/50000000:ℚ), (86697657/200000000:ℚ), (91049051/200000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (3/100:ℚ)],![(108186457/1000000000:ℚ), (109121703/250000000:ℚ), (455326731/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (673/1600:ℚ), (33/400:ℚ), (43/1600:ℚ)],![(54143301/500000000:ℚ), (433642729/1000000000:ℚ), (458070669/1000000000:ℚ)]⟩,
  ⟨![(779/1600:ℚ), (673/1600:ℚ), (33/400:ℚ), (1/100:ℚ)],![(23018443/250000000:ℚ), (213567173/500000000:ℚ), (240395941/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)],![(55639757/500000000:ℚ), (84504567/200000000:ℚ), (466197651/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)],![(23013669/250000000:ℚ), (105988559/250000000:ℚ), (30249443/62500000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (673/1600:ℚ), (19/320:ℚ), (3/100:ℚ)],![(88513207/1000000000:ℚ), (443750143/1000000000:ℚ), (9354733/20000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (1/100:ℚ)],![(17792259/200000000:ℚ), (53324189/125000000:ℚ), (484445193/1000000000:ℚ)]⟩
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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (11490527/33554432:ℚ) (1829543294987,1829543295010) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (22063905/33554432:ℚ) (5145526506810,5145526506836) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (45044959/33554432:ℚ) (15948169632760,15948169632813) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1074877/33554432:ℚ) (42800230795,42800230800) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (66033987/33554432:ℚ) (29241989403510,29241989403724) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (20731363/33554432:ℚ) (4661754681297,4661754681324) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (12823069/33554432:ℚ) (2177054866977,2177054867002) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (46377501/33554432:ℚ) (16702377315132,16702377315193) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(6078399/8388608:ℚ), (2231677/33554432:ℚ), (666271/16777216:ℚ)]

private def mixed_0 : ℚ := (-7990217/33554432:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 2 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def pw17 := cornerPower qLo qHi (8983267/16777216:ℚ) (3715544918794,3715544918822) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (16182557/16777216:ℚ) (9444071754964,9444071754970) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (17371875/16777216:ℚ) (10567576743029,10567576743036) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw17,pw18,pw17,pw19]⟩

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw12,pw12,pw12,pw12]⟩

private def pw20 := cornerPower qLo qHi (24217613/33554432:ℚ) (5964031081843,5964031081867) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (26114035/33554432:ℚ) (6721028946018,6721028946039) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (9336819/33554432:ℚ) (1316656762883,1316656762904) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (7440397/33554432:ℚ) (918736107069,918736107087) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw20,pw21,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw24.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw24 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw25 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(11490527/16777216:ℚ), (948211/8388608:ℚ), (0:ℚ)]

private def mixed_100 : ℚ := (-482195/4194304:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 2 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw25,pw26,pw27,pw28] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw29 := cornerPower qLo qHi (5131431/8388608:ℚ) (4588677381201,4588677381228) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (5354329/8388608:ℚ) (4908585149402,4908585149429) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (3257177/8388608:ℚ) (2232649089024,2232649089049) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (3034279/8388608:ℚ) (1995382020129,1995382020154) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw29,pw30,pw31,pw32]⟩

private def pw33 := cornerPower qLo qHi (24933299/33554432:ℚ) (6245786780076,6245786780099) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (17009741/33554432:ℚ) (3406852584316,3406852584344) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (42175565/33554432:ℚ) (14368262010812,14368262010851) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw33,pw34,pw35,pw34]⟩

private def gap3Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw36 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw36.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw36 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(12823069/16777216:ℚ), (111449/1048576:ℚ), (0:ℚ)]

private def mixed_1010 : ℚ := (-113357/1048576:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 2 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw25,pw37,pw38,pw39] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw40 := cornerPower qLo qHi (23054309/33554432:ℚ) (5516385752227,5516385752252) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (18888731/33554432:ℚ) (4022325281945,4022325281972) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (27277339/33554432:ℚ) (7201715595264,7201715595283) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (2111515/33554432:ℚ) (124799609160,124799609167) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw24,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (13547433/16777216:ℚ) (7125507655488,7125507655508) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (11618391/16777216:ℚ) (5585748013274,5585748013299) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (3229783/16777216:ℚ) (734320323411,734320323427) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw44,pw45,pw45,pw46]⟩

private def pw47 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw47.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw48 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(6208691/8388608:ℚ), (502415/4194304:ℚ), (-56619/16777216:ℚ)]

private def mixed_10110 : ℚ := (-87167/524288:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 2 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw49,pw50,pw51] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw52 := cornerPower qLo qHi (28388469/33554432:ℚ) (7672186818328,7672186818345) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (21943179/33554432:ℚ) (5100974103786,5100974103812) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (38720395/33554432:ℚ) (12547830385733,12547830385755) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw52,pw53,pw54,pw53]⟩

private def pw55 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw55.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(5924231/8388608:ℚ), (-53955/524288:ℚ), (227841/16777216:ℚ)]

private def mixed_10111 : ℚ := (585387/2097152:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 2 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw58,pw37] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def pw59 := cornerPower qLo qHi (24593247/33554432:ℚ) (6111314560692,6111314560715) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (42515617/33554432:ℚ) (14552309319011,14552309319050) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw59,pw60,pw59,pw59]⟩

private def pw61 := cornerPower qLo qHi (19898853/33554432:ℚ) (4368550701895,4368550701922) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (30432795/33554432:ℚ) (8566133320683,8566133320695) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (3121637/33554432:ℚ) (231910921099,231910921108) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw61,pw62,pw63,pw61]⟩

private def pw64 := cornerPower qLo qHi (13458679/16777216:ℚ) (7051660801595,7051660801614) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (20095753/16777216:ℚ) (13311785650671,13311785650699) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (5070071/16777216:ℚ) (1500671755728,1500671755750) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw64,pw65,pw66,pw66]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw55.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_1100 : Fin 3 → ℚ := ![(6848081/8388608:ℚ), (978311/8388608:ℚ), (2356341/16777216:ℚ)]

private def mixed_1100 : ℚ := (-24487/262144:ℚ)

private def form_1100 : CornerBilinear := cornerBilinearOf 2 shift_1100 mixed_1100

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100) (cross:=mixed_1100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100) (ps:=profiles) box_1100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw58,pw25,pw67] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw68 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (23564947/33554432:ℚ) (5711294146556,5711294146581) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (35155309/33554432:ℚ) (10766666732728,10766666732736) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (6787731/33554432:ℚ) (794320871767,794320871784) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (15176339/33554432:ℚ) (2843472736427,2843472736454) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw12,pw68,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (27871441/33554432:ℚ) (7451901906819,7451901906837) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (30848815/33554432:ℚ) (8752473235438,8752473235449) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (5682991/33554432:ℚ) (599404273478,599404273492) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (2705617/33554432:ℚ) (184871320078,184871320086) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw68,![pw73,pw74,pw75,pw76]⟩

private def gap8Cap : ℚ := 4*(pw24.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw24 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw55.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(1011329/2097152:ℚ), (135119/1048576:ℚ), (-132741/16777216:ℚ)]

private def mixed_11010 : ℚ := (6133/1048576:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 2 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt6 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw67,pw77,pw78] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw79 := cornerPower qLo qHi (31679431/33554432:ℚ) (9128921945091,9128921945100) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (35429433/33554432:ℚ) (10900032594416,10900032594425) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (1875001/33554432:ℚ) (103381012747,103381012753) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw79,pw80,pw81,pw81]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw25.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw25 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_11011 : Fin 3 → ℚ := ![(5448851/8388608:ℚ), (193157/2097152:ℚ), (329745/16777216:ℚ)]

private def mixed_11011 : ℚ := (-455579/2097152:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 2 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt14 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw26,pw82,pw83,pw84] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw85 := cornerPower qLo qHi (25619117/33554432:ℚ) (6520261370507,6520261370529) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (24712531/33554432:ℚ) (6158361914334,6158361914358) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (16323923/33554432:ℚ) (3191721934943,3191721934971) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (453293/33554432:ℚ) (10892241369,10892241373) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw24,pw12,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (3720253/4194304:ℚ) (8268816956257,8268816956271) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (3619779/4194304:ℚ) (7917672050595,7917672050610) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (1522627/4194304:ℚ) (2006833273767,2006833273792) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (474051/4194304:ℚ) (315720141000,315720141011) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw24,pw68,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_111000 : Fin 3 → ℚ := ![(1885479/2097152:ℚ), (135119/1048576:ℚ), (-132741/16777216:ℚ)]

private def mixed_111000 : ℚ := (-489079/1048576:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 2 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt16 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw94,pw55,pw47] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw95 := cornerPower qLo qHi (3878285/4194304:ℚ) (8832411284747,8832411284757) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (3461747/4194304:ℚ) (7376838347766,7376838347784) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (2413171/4194304:ℚ) (4163851078203,4163851078231) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (1364595/4194304:ℚ) (1686876633132,1686876633155) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw12,pw68,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_111001 : Fin 3 → ℚ := ![(2295569/4194304:ℚ), (-5003/131072:ℚ), (167831/2097152:ℚ)]

private def mixed_111001 : ℚ := (211493/1048576:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 2 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt10 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw56,pw57,pw99] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw100 := cornerPower qLo qHi (226039/262144:ℚ) (7906736942825,7906736942840) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (232713/262144:ℚ) (8279934195581,8279934195595) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (68873/262144:ℚ) (1202108471223,1202108471243) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (3337/262144:ℚ) (9912994819,9912994823) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw36,pw68,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (32700811/33554432:ℚ) (9599798147294,9599798147300) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (34408053/33554432:ℚ) (10406202404292,10406202404298) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (5047925/33554432:ℚ) (496765248197,496765248210) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw36,pw0,![pw104,pw105,pw106,pw106]⟩

private def pw107 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap11Cap : ℚ := 4*(pw107.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw107 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw109 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_1110100 : Fin 3 → ℚ := ![(57193/131072:ℚ), (193157/2097152:ℚ), (329745/16777216:ℚ)]

private def mixed_1110100 : ℚ := (40171/524288:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 2 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw67,pw77,pw109] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half false true

private def pw110 := cornerPower qLo qHi (8261103/8388608:ℚ) (9760162449168,9760162449173) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (8516113/8388608:ℚ) (10241979585810,10241979585815) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (2224657/8388608:ℚ) (1220070915950,1220070915970) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw110,pw111,pw112,pw112]⟩

private def pw113 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw113.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1110101 : Fin 3 → ℚ := ![(-188173/2097152:ℚ), (-29473/2097152:ℚ), (716503/8388608:ℚ)]

private def mixed_1110101 : ℚ := (485431/524288:ℚ)

private def form_1110101 : CornerBilinear := cornerBilinearOf 2 shift_1110101 mixed_1110101

private theorem check_1110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110101) (cross:=mixed_1110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110101) (ps:=profiles) box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt19 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw114,pw51,pw77] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw115 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (31660837/33554432:ℚ) (9120430934712,9120430934721) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (31253723/33554432:ℚ) (8935253250264,8935253250273) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (10282203/33554432:ℚ) (1534130376836,1534130376858) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (6087899/33554432:ℚ) (668490299838,668490299853) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw24,pw115,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (32537883/33554432:ℚ) (9524100127442,9524100127448) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (30376677/33554432:ℚ) (8541110871730,8541110871742) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (17793765/33554432:ℚ) (3659074865914,3659074865941) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (13599461/33554432:ℚ) (2389642964878,2389642964904) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw12,pw115,![pw120,pw121,pw122,pw123]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw25.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw25 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_1110110 : Fin 3 → ℚ := ![(151697/1048576:ℚ), (-188871/2097152:ℚ), (997793/8388608:ℚ)]

private def mixed_1110110 : ℚ := (193605/262144:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 2 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt24 pt20 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw94,pw78,pw124] (by decide +kernel) (gx:=gap5Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw125 := cornerPower qLo qHi (4162415/4194304:ℚ) (9879764657646,9879764657650) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (4226193/4194304:ℚ) (10120771275028,10120771275032) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2129041/4194304:ℚ) (3414025600204,3414025600232) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw125,pw126,pw127,pw127]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw56.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110111 : Fin 3 → ℚ := ![(-259427/1048576:ℚ), (91439/2097152:ℚ), (4177/2097152:ℚ)]

private def mixed_1110111 : ℚ := (311069/262144:ℚ)

private def form_1110111 : CornerBilinear := cornerBilinearOf 2 shift_1110111 mixed_1110111

private theorem check_1110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111) (cross:=mixed_1110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111) (ps:=profiles) box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw114,pw39,pw39] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw128 := cornerPower qLo qHi (15674379/16777216:ℚ) (8978354869932,8978354869942) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (13685749/16777216:ℚ) (7241157041992,7241157042011) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (17880053/16777216:ℚ) (11061715359010,11061715359021) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw68,![pw128,pw129,pw130,pw129]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_11110 : Fin 3 → ℚ := ![(5152755/8388608:ℚ), (-708235/4194304:ℚ), (781031/16777216:ℚ)]

private def mixed_11110 : ℚ := (971125/2097152:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 2 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt20 pt11 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw50,pw131,pw50] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw132 := cornerPower qLo qHi (7846475/8388608:ℚ) (8995220833229,8995220833239) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (6833589/8388608:ℚ) (7225589456996,7225589457015) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (4736437/8388608:ℚ) (4041586371938,4041586371966) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw68,pw68,![pw132,pw133,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (8104217/8388608:ℚ) (9468018587440,9468018587446) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (7624423/8388608:ℚ) (8595103908675,8595103908687) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (6575847/8388608:ℚ) (6798434498570,6798434498591) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (5527271/8388608:ℚ) (5162235989034,5162235989060) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw68,pw115,![pw135,pw136,pw137,pw138]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(475437/2097152:ℚ), (-375721/2097152:ℚ), (653707/8388608:ℚ)]

private def mixed_1111100 : ℚ := (480635/524288:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt25 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw94,pw50,pw14] (by decide +kernel) (gx:=gap9Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw139 := cornerPower qLo qHi (33212473/33554432:ℚ) (9838955886626,9838955886630) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (29702087/33554432:ℚ) (8242439133022,8242439133036) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (33896391/33554432:ℚ) (10162007049582,10162007049586) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw0,pw115,![pw139,pw140,pw141,pw140]⟩

private def pw142 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_1111101 : Fin 3 → ℚ := ![(1153491/524288:ℚ), (3564425/2097152:ℚ), (-5880937/4194304:ℚ)]

private def mixed_1111101 : ℚ := (-832747/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw94,pw142,pw93] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw143 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (32876023/33554432:ℚ) (9681449986961,9681449986966) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (32135689/33554432:ℚ) (9338185490920,9338185490928) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (17455625/33554432:ℚ) (3549479555185,3549479555213) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (15358473/33554432:ℚ) (2897749171109,2897749171136) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw12,pw143,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (16662875/16777216:ℚ) (9892196290797,9892196290800) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (15842981/16777216:ℚ) (9131905039388,9131905039397) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (12697253/16777216:ℚ) (6429889260772,6429889260794) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (11648677/16777216:ℚ) (5608843500601,5608843500625) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw68,pw143,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw56.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111100 : Fin 3 → ℚ := ![(12305707/4194304:ℚ), (115745/65536:ℚ), (-27249513/16777216:ℚ)]

private def mixed_11111100 : ℚ := (-285371/131072:ℚ)

private def form_11111100 : CornerBilinear := cornerBilinearOf 2 shift_11111100 mixed_11111100

private theorem check_11111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111100) (cross:=mixed_11111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111100) (ps:=profiles) box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw26,pw48,pw57] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def pw153 := cornerPower qLo qHi (33903603/33554432:ℚ) (10165434157381,10165434157385) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (33205261/33554432:ℚ) (9835569824484,9835569824488) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (24816653/33554432:ℚ) (6199537901779,6199537901802) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw68,pw0,![pw153,pw154,pw155,pw155]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw94.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111101 : Fin 3 → ℚ := ![(6062917/4194304:ℚ), (934391/1048576:ℚ), (-6743289/8388608:ℚ)]

private def mixed_11111101 : ℚ := (-38639/65536:ℚ)

private def form_11111101 : CornerBilinear := cornerBilinearOf 2 shift_11111101 mixed_11111101

private theorem check_11111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111101) (cross:=mixed_11111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111101) (ps:=profiles) box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt26 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw114,pw49,pw25] (by decide +kernel) (gx:=gap9Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def pw156 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw156,pw157,pw157,pw157]⟩

private def shift_1111111 : Fin 3 → ℚ := ![(3413847/4194304:ℚ), (616909/2097152:ℚ), (-22587/131072:ℚ)]

private def mixed_1111111 : ℚ := (-541/131072:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 2 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt33 pt30 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw108,pw114,pw26] (by decide +kernel) (gx:=gap10Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 true check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (673/1600:ℚ), (33/400:ℚ), (43/1600:ℚ)], ![(779/1600:ℚ), (673/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (19/320:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(5563323/50000000:ℚ), (86697657/200000000:ℚ), (91049051/200000000:ℚ)], ![(108186457/1000000000:ℚ), (109121703/250000000:ℚ), (455326731/1000000000:ℚ)], ![(54143301/500000000:ℚ), (433642729/1000000000:ℚ), (458070669/1000000000:ℚ)], ![(23018443/250000000:ℚ), (213567173/500000000:ℚ), (240395941/500000000:ℚ)], ![(55639757/500000000:ℚ), (84504567/200000000:ℚ), (466197651/1000000000:ℚ)], ![(23013669/250000000:ℚ), (105988559/250000000:ℚ), (30249443/62500000:ℚ)], ![(88513207/1000000000:ℚ), (443750143/1000000000:ℚ), (9354733/20000000:ℚ)], ![(17792259/200000000:ℚ), (53324189/125000000:ℚ), (484445193/1000000000:ℚ)]]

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


end HlawkaSeamThinStrip111000Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (1/4:ℚ), (1/4:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (13/50:ℚ), (13/50:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (229/800:ℚ), (171/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (229/800:ℚ), (187/800:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (1/4:ℚ), (1/4:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (31/160:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (229/800:ℚ), (171/800:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(6843213/25000000:ℚ), (276492217/1000000000:ℚ), (449779263/1000000000:ℚ)], ![(266621683/1000000000:ℚ), (133182737/500000000:ℚ), (467012843/1000000000:ℚ)], ![(29765151/125000000:ℚ), (154102443/500000000:ℚ), (226836953/500000000:ℚ)], ![(30064509/125000000:ℚ), (292002093/1000000000:ℚ), (93496367/200000000:ℚ)], ![(33239959/125000000:ℚ), (26586919/100000000:ℚ), (234105569/500000000:ℚ)], ![(128303961/500000000:ℚ), (256850763/1000000000:ℚ), (97308263/200000000:ℚ)], ![(110195389/500000000:ℚ), (311386867/1000000000:ℚ), (93644471/200000000:ℚ)], ![(221066093/1000000000:ℚ), (292458301/1000000000:ℚ), (243237803/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (167/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (673/1600:ℚ), (33/400:ℚ), (43/1600:ℚ)], ![(779/1600:ℚ), (673/1600:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (33/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (19/320:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (673/1600:ℚ), (127/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(5563323/50000000:ℚ), (86697657/200000000:ℚ), (91049051/200000000:ℚ)], ![(108186457/1000000000:ℚ), (109121703/250000000:ℚ), (455326731/1000000000:ℚ)], ![(54143301/500000000:ℚ), (433642729/1000000000:ℚ), (458070669/1000000000:ℚ)], ![(23018443/250000000:ℚ), (213567173/500000000:ℚ), (240395941/500000000:ℚ)], ![(55639757/500000000:ℚ), (84504567/200000000:ℚ), (466197651/1000000000:ℚ)], ![(23013669/250000000:ℚ), (105988559/250000000:ℚ), (30249443/62500000:ℚ)], ![(88513207/1000000000:ℚ), (443750143/1000000000:ℚ), (9354733/20000000:ℚ)], ![(17792259/200000000:ℚ), (53324189/125000000:ℚ), (484445193/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip11010Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamThinStrip111000Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

