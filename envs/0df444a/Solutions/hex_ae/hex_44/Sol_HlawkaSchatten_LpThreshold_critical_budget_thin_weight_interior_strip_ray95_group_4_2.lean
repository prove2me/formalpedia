-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T00:53:19.900366+00:00
-- url     : https://prove2.me/submissions/137def41-a0f0-4c3b-9d08-8fda48e919c1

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

namespace HlawkaSeamThinStrip111100Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)],![(146656837/1000000000:ℚ), (40140753/100000000:ℚ), (451935633/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)],![(127083169/1000000000:ℚ), (209719733/500000000:ℚ), (90695473/200000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)],![(127831359/1000000000:ℚ), (403701079/1000000000:ℚ), (234233781/500000000:ℚ)]⟩,
  ⟨![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)],![(29559011/200000000:ℚ), (390854663/1000000000:ℚ), (230675141/500000000:ℚ)]⟩,
  ⟨![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)],![(111336093/1000000000:ℚ), (427437439/1000000000:ℚ), (115306617/250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (73/200:ℚ), (23/200:ℚ), (3/100:ℚ)],![(4483857/31250000:ℚ), (391279429/1000000000:ℚ), (465237147/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)],![(143663039/1000000000:ℚ), (193771719/500000000:ℚ), (468793523/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)],![(1997337/15625000:ℚ), (387638067/1000000000:ℚ), (96906473/200000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)],![(27776581/250000000:ℚ), (423619329/1000000000:ℚ), (465274347/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)],![(53772173/500000000:ℚ), (423710177/1000000000:ℚ), (468745477/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)],![(54022101/500000000:ℚ), (203586687/500000000:ℚ), (60597803/125000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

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

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (11251265/16777216:ℚ) (5308595289695,5308595289721) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (22303167/16777216:ℚ) (15702734519069,15702734519120) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (14942265/33554432:ℚ) (2774275872968,2774275872995) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (35389383/33554432:ℚ) (10880509822906,10880509822915) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (31719481/33554432:ℚ) (9147220810436,9147220810445) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (256193/524288:ℚ) (3214196685492,3214196685520) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (530239/524288:ℚ) (10180499573409,10180499573413) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (518337/524288:ℚ) (9820694936674,9820694936678) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (9572649/33554432:ℚ) (1369754646167,1369754646188) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (23981783/33554432:ℚ) (5872243015700,5872243015724) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (26349865/33554432:ℚ) (6817483781704,6817483781724) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(3723277/4194304:ℚ), (1877777/4194304:ℚ), (2301467/8388608:ℚ)]

private def mixed_0000 : ℚ := (368281/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half false true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (1306059/4194304:ℚ) (1573635281252,1573635281275) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (2888245/4194304:ℚ) (5535987041852,5535987041877) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (5500363/4194304:ℚ) (15367383493759,15367383493806) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw20,pw21,pw20,pw22]⟩

private def pw23 := cornerPower qLo qHi (1904117/16777216:ℚ) (317810913768,317810913779) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (6484491/16777216:ℚ) (2216448959678,2216448959704) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (10292725/16777216:ℚ) (4609858103613,4609858103640) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (18681333/16777216:ℚ) (11857651314015,11857651314032) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_0001 : Fin 3 → ℚ := ![(3486303/4194304:ℚ), (1403829/4194304:ℚ), (874185/4194304:ℚ)]

private def mixed_0001 : ℚ := (183465/4194304:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw27,pw28,pw29] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw30 := cornerPower qLo qHi (2731209/8388608:ℚ) (1688854963469,1688854963492) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (7754551/8388608:ℚ) (8828767675360,8828767675370) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (9022665/8388608:ℚ) (11224216408206,11224216408218) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw30,pw31,pw32,pw30]⟩

private def pw33 := cornerPower qLo qHi (783795/4194304:ℚ) (700522860508,700522860524) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (2361933/4194304:ℚ) (4024598009024,4024598009051) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (3929523/4194304:ℚ) (9018073109499,9018073109508) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2880947/4194304:ℚ) (5513832504087,5513832504112) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw38.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_00100 : Fin 3 → ℚ := ![(15805951/16777216:ℚ), (556159/1048576:ℚ), (1607155/4194304:ℚ)]

private def mixed_00100 : ℚ := (178785/524288:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw40,pw41,pw28] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw42 := cornerPower qLo qHi (2129477/8388608:ℚ) (1138377930078,1138377930098) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (7307707/8388608:ℚ) (8036127887793,8036127887808) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (9469509/8388608:ℚ) (12117933367149,12117933367168) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw37,![pw42,pw43,pw44,pw42]⟩

private def pw45 := cornerPower qLo qHi (1063865/8388608:ℚ) (378966022738,378966022749) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (4179015/8388608:ℚ) (3314095621724,3314095621752) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (8403897/8388608:ℚ) (10028902776384,10028902776387) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (5258169/8388608:ℚ) (4769598933373,4769598933400) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw50.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(3786839/4194304:ℚ), (1129547/2097152:ℚ), (59285/262144:ℚ)]

private def mixed_001010 : ℚ := (98007/262144:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw52,pw53,pw15] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw54 := cornerPower qLo qHi (6996683/33554432:ℚ) (833424161613,833424161630) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (26557749/33554432:ℚ) (6902928587044,6902928587064) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (40551115/33554432:ℚ) (13501057149270,13501057149300) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw54,pw55,pw56,pw54]⟩

private def pw57 := cornerPower qLo qHi (1154909/16777216:ℚ) (143880107706,143880107713) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (7233699/16777216:ℚ) (2635839443996,2635839444023) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (17932125/16777216:ℚ) (11112818377059,11112818377070) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (9543517/16777216:ℚ) (4089460787624,4089460787651) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw57,pw58,pw59,pw60]⟩

private def gap4Cap : ℚ := 4*(pw49.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw49 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_001011 : Fin 3 → ℚ := ![(14400169/16777216:ℚ), (3701743/8388608:ℚ), (-272907/2097152:ℚ)]

private def mixed_001011 : ℚ := (-424417/1048576:ℚ)

private def form_001011 : CornerBilinear := cornerBilinearOf 0 shift_001011 mixed_001011

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001011) (cross:=mixed_001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001011) (ps:=profiles) box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw62,pw63,pw64] (by decide +kernel) (gx:=gap0Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw65 := cornerPower qLo qHi (825771/4194304:ℚ) (760909536071,760909536087) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (2319957/4194304:ℚ) (3911824774561,3911824774589) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (2922923/4194304:ℚ) (5641706273296,5641706273321) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (3971499/4194304:ℚ) (9171233596730,9171233596739) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (1801469/16777216:ℚ) (291087644855,291087644865) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (6587139/16777216:ℚ) (2272315666524,2272315666550) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (14384381/16777216:ℚ) (7835721426376,7835721426392) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw69,pw70,pw71,pw71]⟩

private def pw72 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_001100 : Fin 3 → ℚ := ![(15008561/16777216:ℚ), (1825941/4194304:ℚ), (1490133/4194304:ℚ)]

private def mixed_001100 : ℚ := (299059/1048576:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 0 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt7 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw73,pw52,pw17] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw74 := cornerPower qLo qHi (514007/16777216:ℚ) (39880596688,39880596693) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (3680297/16777216:ℚ) (903166906781,903166906799) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (13096919/16777216:ℚ) (6753611703150,6753611703171) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (17291223/16777216:ℚ) (10489921221580,10489921221586) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw74,pw75,pw76,pw77]⟩

private def gap5Cap : ℚ := 4*(pw37.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw37 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_001101 : Fin 3 → ℚ := ![(7512505/8388608:ℚ), (921195/2097152:ℚ), (353521/1048576:ℚ)]

private def mixed_001101 : ℚ := (111505/524288:ℚ)

private def form_001101 : CornerBilinear := cornerBilinearOf 0 shift_001101 mixed_001101

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101) (cross:=mixed_001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101) (ps:=profiles) box_001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt5 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw79,pw62,pw80] (by decide +kernel) (gx:=gap5Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw81 := cornerPower qLo qHi (2158459/33554432:ℚ) (129225742124,129225742131) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (10424453/33554432:ℚ) (1567905566229,1567905566252) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (31518587/33554432:ℚ) (9055568567162,9055568567172) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (27324283/33554432:ℚ) (7221369622217,7221369622236) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_0011100 : Fin 3 → ℚ := ![(1995577/2097152:ℚ), (666931/1048576:ℚ), (611547/1048576:ℚ)]

private def mixed_0011100 : ℚ := (570421/524288:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt13 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw86,pw27,pw62] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half true true

private def box_00111010 : RayRectangle := box_0011101.half true false

private def pw87 := cornerPower qLo qHi (3494853/33554432:ℚ) (277369105291,277369105301) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (15379515/33554432:ℚ) (2904044127424,2904044127451) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (34952133/33554432:ℚ) (10668209772465,10668209772472) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (20272069/33554432:ℚ) (4499125199393,4499125199420) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw49,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (690241/16777216:ℚ) (63633691963,63633691968) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (4552639/16777216:ℚ) (1265282209078,1265282209098) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (16418881/16777216:ℚ) (9663597917787,9663597917792) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (13273153/16777216:ℚ) (6898215057098,6898215057118) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw13,pw49,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw96 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw96.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_00111010 : Fin 3 → ℚ := ![(3811995/4194304:ℚ), (2062563/4194304:ℚ), (253229/1048576:ℚ)]

private def mixed_00111010 : ℚ := (-8685/131072:ℚ)

private def form_00111010 : CornerBilinear := cornerBilinearOf 0 shift_00111010 mixed_00111010

private theorem check_00111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111010) (cross:=mixed_00111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111010) (ps:=profiles) box_00111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt16 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw14,pw40,pw98] (by decide +kernel) (gx:=gap2Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_00111011 : RayRectangle := box_0011101.half true true

private def pw99 := cornerPower qLo qHi (279333/16777216:ℚ) (15170134119,15170134123) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (3914971/16777216:ℚ) (996133200117,996133200135) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (17056549/16777216:ℚ) (10265171145050,10265171145055) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (12862245/16777216:ℚ) (6562818372647,6562818372669) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw99,pw100,pw101,pw102]⟩

private def gap7Cap : ℚ := 4*(pw95.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw95 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00111011 : Fin 3 → ℚ := ![(7792365/8388608:ℚ), (152697/262144:ℚ), (589979/1048576:ℚ)]

private def mixed_00111011 : ℚ := (363219/262144:ℚ)

private def form_00111011 : CornerBilinear := cornerBilinearOf 0 shift_00111011 mixed_00111011

private theorem check_00111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111011) (cross:=mixed_00111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111011) (ps:=profiles) box_00111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt11 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw39,pw41,pw28] (by decide +kernel) (gx:=gap2Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_split box_0011101 true check_00111010 check_00111011

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw103 := cornerPower qLo qHi (2227321/33554432:ℚ) (135820821017,135820821024) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (10355591/33554432:ℚ) (1551521391238,1551521391261) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (27393145/33554432:ℚ) (7250235802156,7250235802174) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (31587449/33554432:ℚ) (9086946545262,9086946545271) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (1004669/33554432:ℚ) (38454752319,38454752323) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (7383939/33554432:ℚ) (907711243756,907711243773) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (30364797/33554432:ℚ) (8535817165394,8535817165406) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw107,pw108,pw109,pw109]⟩

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_00111100 : Fin 3 → ℚ := ![(7813635/8388608:ℚ), (1165189/2097152:ℚ), (1096327/2097152:ℚ)]

private def mixed_00111100 : ℚ := (221827/262144:ℚ)

private def form_00111100 : CornerBilinear := cornerBilinearOf 0 shift_00111100 mixed_00111100

private theorem check_00111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111100) (cross:=mixed_00111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111100) (ps:=profiles) box_00111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw110,pw17,pw17] (by decide +kernel) (gx:=gap3Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw111 := cornerPower qLo qHi (28019/16777216:ℚ) (396401719,396401722) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (2069133/16777216:ℚ) (362558152072,362558152083) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (14708083/16777216:ℚ) (8117036196964,8117036196979) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (16805235/16777216:ℚ) (10026482791564,10026482791567) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw19,pw37,![pw111,pw112,pw113,pw114]⟩

private def pw115 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw116 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_00111101 : Fin 3 → ℚ := ![(7930639/8388608:ℚ), (1399197/2097152:ℚ), (140647/262144:ℚ)]

private def mixed_00111101 : ℚ := (62669/65536:ℚ)

private def form_00111101 : CornerBilinear := cornerBilinearOf 0 shift_00111101 mixed_00111101

private theorem check_00111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111101) (cross:=mixed_00111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111101) (ps:=profiles) box_00111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt14 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw72,pw116,pw27] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw117 := cornerPower qLo qHi (446355/33554432:ℚ) (10629191056,10629191059) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (5845101/33554432:ℚ) (626729639188,626729639202) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (31903635/33554432:ℚ) (9231534769194,9231534769202) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (29806483/33554432:ℚ) (8288403114800,8288403114813) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw37,pw49,![pw117,pw118,pw119,pw120]⟩

private def shift_001111100 : Fin 3 → ℚ := ![(15950793/16777216:ℚ), (43209/65536:ℚ), (709925/1048576:ℚ)]

private def mixed_001111100 : ℚ := (219663/131072:ℚ)

private def form_001111100 : CornerBilinear := cornerBilinearOf 0 shift_001111100 mixed_001111100

private theorem check_001111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111100) (cross:=mixed_001111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111100) (ps:=profiles) box_001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw72,pw18,pw116] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw121 := cornerPower qLo qHi (34879/33554432:ℚ) (186965840,186965843) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (4229183/33554432:ℚ) (375263797826,375263797837) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (33519553/33554432:ℚ) (9983529717488,9983529717491) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (29325249/33554432:ℚ) (8077309490115,8077309490129) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw37,pw19,![pw121,pw122,pw123,pw124]⟩

private def shift_001111101 : Fin 3 → ℚ := ![(2018599/2097152:ℚ), (1503607/2097152:ℚ), (226981/262144:ℚ)]

private def mixed_001111101 : ℚ := (170291/65536:ℚ)

private def form_001111101 : CornerBilinear := cornerBilinearOf 0 shift_001111101 mixed_001111101

private theorem check_001111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111101) (cross:=mixed_001111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111101) (ps:=profiles) box_001111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw61,pw27,pw116] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw125 := cornerPower qLo qHi (54679/8388608:ℚ) (3431461016,3431461019) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (578967/8388608:ℚ) (144477871789,144477871796) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (7809641/8388608:ℚ) (8928385206823,8928385206833) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (8333929/8388608:ℚ) (9896885403277,9896885403281) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw19,pw49,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def shift_001111110 : Fin 3 → ℚ := ![(8141873/8388608:ℚ), (1715641/2097152:ℚ), (386911/524288:ℚ)]

private def mixed_001111110 : ℚ := (35445/16384:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 0 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt22 pt21 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw38,pw17,pw27] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw130 := cornerPower qLo qHi (16771/8388608:ℚ) (527203970,527203973) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (1031805/8388608:ℚ) (361025498541,361025498552) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (7881091/8388608:ℚ) (9058199402238,9058199402247) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw49,pw49,![pw130,pw131,pw132,pw132]⟩

private def pw133 := cornerPower qLo qHi (32703/4194304:ℚ) (4558106196,4558106200) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (294847/4194304:ℚ) (148743528901,148743528908) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (4161601/4194304:ℚ) (9876702554779,9876702554783) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (3899457/4194304:ℚ) (8908955574635,8908955574645) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw49,pw19,![pw133,pw134,pw135,pw136]⟩

private def shift_0011111110 : Fin 3 → ℚ := ![(16288847/16777216:ℚ), (821831/1048576:ℚ), (436197/524288:ℚ)]

private def mixed_0011111110 : ℚ := (76263/32768:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw85,pw18,pw17] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw137 := cornerPower qLo qHi (8385/16777216:ℚ) (58572682,58572685) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1581249/16777216:ℚ) (236740656121,236740656130) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (16244543/16777216:ℚ) (9501471605049,9501471605056) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (15720255/16777216:ℚ) (9020040121074,9020040121083) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw49,pw95,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (531875/33554432:ℚ) (14033373962,14033373965) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1580451/33554432:ℚ) (78850440453,78850440458) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (31973981/33554432:ℚ) (9263817632338,9263817632346) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (33022557/33554432:ℚ) (9749933175596,9749933175600) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw19,pw95,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw129.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111110 : Fin 3 → ℚ := ![(7966091/8388608:ℚ), (152083/524288:ℚ), (211129/524288:ℚ)]

private def mixed_00111111110 : ℚ := (-229305/32768:ℚ)

private def form_00111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111110 mixed_00111111110

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111110) (cross:=mixed_00111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111110) (ps:=profiles) box_00111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt24 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw50,pw17,pw18] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw146 := cornerPower qLo qHi (182197/33554432:ℚ) (2568793548,2568793551) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (2279349/33554432:ℚ) (140883580054,140883580061) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (32323659/33554432:ℚ) (9424906469571,9424906469578) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw95,pw95,![pw146,pw147,pw148,pw148]⟩

private def pw149 := cornerPower qLo qHi (492081/33554432:ℚ) (12406040376,12406040380) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1540657/33554432:ℚ) (75726964134,75726964140) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (33062351/33554432:ℚ) (9768561789645,9768561789650) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (32013775/33554432:ℚ) (9282098125390,9282098125398) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw95,pw19,![pw149,pw150,pw151,pw152]⟩

private def gap9Cap : ℚ := 4*(pw145.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw145 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111110 : Fin 3 → ℚ := ![(8027339/8388608:ℚ), (293831/524288:ℚ), (74687/262144:ℚ)]

private def mixed_001111111110 : ℚ := (-32515/8192:ℚ)

private def form_001111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111110 mixed_001111111110

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111110) (cross:=mixed_001111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111110) (ps:=profiles) box_001111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt26 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw50,pw18,pw17] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def pw153 := cornerPower qLo qHi (477231/16777216:ℚ) (35453722714,35453722718) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (16299985/16777216:ℚ) (9552920299762,9552920299768) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw153,pw153,pw154,pw154]⟩

private def shift_001111111111 : Fin 3 → ℚ := ![(7911377/8388608:ℚ), (61907/524288:ℚ), (101701/524288:ℚ)]

private def mixed_001111111111 : ℚ := (-112703/16384:ℚ)

private def form_001111111111 : CornerBilinear := cornerBilinearOf 0 shift_001111111111 mixed_001111111111

private theorem check_001111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111) (cross:=mixed_001111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111) (ps:=profiles) box_001111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt28 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw115,pw18,pw18] (by decide +kernel) (gx:=gap9Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_00111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111 :=
  adaptiveCornerCheck_split box_00111111111 false check_001111111110 check_001111111111

private theorem check_0011111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_split box_0011111111 true check_00111111110 check_00111111111

private theorem check_001111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw155 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw155,pw155,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (9606153/33554432:ℚ) (1377360893328,1377360893350) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (7171063/33554432:ℚ) (866585584183,866585584201) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (57502711/33554432:ℚ) (23484625382640,23484625382778) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw157,pw158,pw158,pw159]⟩

private def gap10Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw161 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(3486303/4194304:ℚ), (35791/1048576:ℚ), (874185/4194304:ℚ)]

private def mixed_010 : ℚ := (-2790173/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw73,pw160,pw161] (by decide +kernel) (gx:=gap10Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw162 := cornerPower qLo qHi (344345/16777216:ℚ) (21135737026,21135737029) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (8044263/16777216:ℚ) (3119081046846,3119081046873) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (24821479/16777216:ℚ) (18604346526184,18604346526265) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw162,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (6011861/33554432:ℚ) (655305147283,655305147298) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (2376747/33554432:ℚ) (150543677202,150543677210) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (19153963/33554432:ℚ) (4112212070656,4112212070683) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (44319787/33554432:ℚ) (15543155374002,15543155374051) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw165,pw166,pw167,pw168]⟩

private def gap11Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw170 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_01100 : Fin 3 → ℚ := ![(7512505/8388608:ℚ), (-597109/4194304:ℚ), (353521/1048576:ℚ)]

private def mixed_01100 : ℚ := (-2542951/2097152:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt14 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw110,pw169,pw170] (by decide +kernel) (gx:=gap11Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw171 := cornerPower qLo qHi (52059/2097152:ℚ) (28570817215,28570817220) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (1520805/2097152:ℚ) (6009085388503,6009085388526) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (2569381/2097152:ℚ) (13797216292375,13797216292408) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw171,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (29115/262144:ℚ) (307096688298,307096688308) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (3653/262144:ℚ) (11441515378,11441515382) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (200261/262144:ℚ) (6526027087272,6526027087293) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (298565/262144:ℚ) (12289911452736,12289911452756) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw174,pw175,pw176,pw177]⟩

private def gap12Cap : ℚ := 4*(pw37.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw37 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw178 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(7930639/8388608:ℚ), (-755127/2097152:ℚ), (140647/262144:ℚ)]

private def mixed_0110100 : ℚ := (-240225/65536:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 0 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt21 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw38,pw116,pw178] (by decide +kernel) (gx:=gap12Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw179 := cornerPower qLo qHi (896279/33554432:ℚ) (32089867571,32089867575) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (28463849/33554432:ℚ) (7704500716533,7704500716549) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (36852457/33554432:ℚ) (11602036174747,11602036174761) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw179,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (2149617/33554432:ℚ) (128387723282,128387723289) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (52465/33554432:ℚ) (357096075,357096078) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (29307663/33554432:ℚ) (8069633491487,8069633491502) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (35599119/33554432:ℚ) (10982890916722,10982890916732) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw37,pw49,![pw182,pw183,pw184,pw185]⟩

private def gap13Cap : ℚ := 4*(pw49.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw49 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010100 : Fin 3 → ℚ := ![(8141873/8388608:ℚ), (-812333/2097152:ℚ), (386911/524288:ℚ)]

private def mixed_011010100 : ℚ := (-122323/16384:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 0 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt24 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw50,pw52,pw80] (by decide +kernel) (gx:=gap13Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def pw186 := cornerPower qLo qHi (925999/33554432:ℚ) (33792674019,33792674024) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (30531281/33554432:ℚ) (8610112505026,8610112505038) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (34725585/33554432:ℚ) (10558821127322,10558821127329) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw49,pw49,![pw186,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (1083113/16777216:ℚ) (129963534461,129963534468) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (34537/16777216:ℚ) (552205606,552205609) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (15694103/16777216:ℚ) (8996268359372,8996268359381) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (16742679/16777216:ℚ) (9967392157269,9967392157272) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw49,pw19,![pw189,pw190,pw191,pw192]⟩

private def gap14Cap : ℚ := 4*(pw95.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw95 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010 : Fin 3 → ℚ := ![(7911377/8388608:ℚ), (-40797/262144:ℚ), (156415/524288:ℚ)]

private def mixed_0110101010 : ℚ := (-504481/65536:ℚ)

private def form_0110101010 : CornerBilinear := cornerBilinearOf 0 shift_0110101010 mixed_0110101010

private theorem check_0110101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010) (cross:=mixed_0110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010) (ps:=profiles) box_0110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt31 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw18,pw40] (by decide +kernel) (gx:=gap14Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw193 := cornerPower qLo qHi (948527/8388608:ℚ) (315944483771,315944483781) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (100049/8388608:ℚ) (8940480272,8940480275) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (7440081/8388608:ℚ) (8268068370477,8268068370491) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (8488657/8388608:ℚ) (10189693172812,10189693172817) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw37,pw19,![pw193,pw194,pw195,pw196]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw96.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101011 : Fin 3 → ℚ := ![(2029859/2097152:ℚ), (-289653/524288:ℚ), (212613/1048576:ℚ)]

private def mixed_0110101011 : ℚ := (-50533/8192:ℚ)

private def form_0110101011 : CornerBilinear := cornerBilinearOf 0 shift_0110101011 mixed_0110101011

private theorem check_0110101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101011) (cross:=mixed_0110101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101011) (ps:=profiles) box_0110101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt39 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw129,pw52,pw40] (by decide +kernel) (gx:=gap15Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_011010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw197 := cornerPower qLo qHi (3128895/16777216:ℚ) (698298376329,698298376344) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (1065409/16777216:ℚ) (126612706258,126612706265) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (13648321/16777216:ℚ) (7209794781852,7209794781871) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (17842625/16777216:ℚ) (11025037562561,11025037562571) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw197,pw198,pw199,pw200]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw50.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101011 : Fin 3 → ℚ := ![(7723395/8388608:ℚ), (-183265/1048576:ℚ), (-291859/524288:ℚ)]

private def mixed_01101011 : ℚ := (366759/262144:ℚ)

private def form_01101011 : CornerBilinear := cornerBilinearOf 0 shift_01101011 mixed_01101011

private theorem check_01101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101011) (cross:=mixed_01101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101011) (ps:=profiles) box_01101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt42 pt37 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw115,pw116,pw53] (by decide +kernel) (gx:=gap16Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_0110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw201 := cornerPower qLo qHi (5252831/16777216:ℚ) (1587308934808,1587308934831) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (3135777/16777216:ℚ) (700734295733,700734295748) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (11524385/16777216:ℚ) (5514285253830,5514285253855) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (19912993/16777216:ℚ) (13120415602528,13120415602555) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw201,pw202,pw203,pw204]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw38.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011011 : Fin 3 → ℚ := ![(7383649/8388608:ℚ), (-837/65536:ℚ), (-2161587/4194304:ℚ)]

private def mixed_011011 : ℚ := (931045/1048576:ℚ)

private def form_011011 : CornerBilinear := cornerBilinearOf 0 shift_011011 mixed_011011

private theorem check_011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011) (cross:=mixed_011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011) (ps:=profiles) box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt43 pt35 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw85,pw98,pw16] (by decide +kernel) (gx:=gap17Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw205 := cornerPower qLo qHi (4535179/8388608:ℚ) (3772799277645,3772799277672) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (3853429/8388608:ℚ) (2914286502195,2914286502222) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (12242037/8388608:ℚ) (18205115858317,18205115858393) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw205,pw206,pw206,pw207]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(869163/1048576:ℚ), (376777/4194304:ℚ), (-2710773/8388608:ℚ)]

private def mixed_0111 : ℚ := (1282409/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt44 pt33 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw39,pw15,pw208] (by decide +kernel) (gx:=gap18Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw209 := cornerPower qLo qHi (1649739/33554432:ℚ) (84399260397,84399260403) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (15127477/33554432:ℚ) (2828976243773,2828976243800) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (51981387/33554432:ℚ) (20012353091217,20012353091313) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw209,pw210,pw211,pw209]⟩

private def pw212 := cornerPower qLo qHi (1729413/33554432:ℚ) (90950310340,90950310346) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (48602235/33554432:ℚ) (17989973760745,17989973760819) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (15047803/33554432:ℚ) (2805397080089,2805397080116) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw212,pw212,pw213,pw214]⟩

private def pw215 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(14400169/16777216:ℚ), (3701743/8388608:ℚ), (2828545/4194304:ℚ)]

private def mixed_1000 : ℚ := (1307713/4194304:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt46 pt11 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw28,pw215,pw86] (by decide +kernel) (gx:=gap0Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw216 := cornerPower qLo qHi (101119/16777216:ℚ) (3030833948,3030833951) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (4093185/16777216:ℚ) (1068954492607,1068954492626) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (21072639/16777216:ℚ) (14351911649934,14351911649972) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (8489727/16777216:ℚ) (3397242999985,3397243000013) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (742555/16777216:ℚ) (71445455932,71445455937) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (20228965/16777216:ℚ) (13451916839346,13451916839375) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (11840357/16777216:ℚ) (5755828482792,5755828482816) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw220,pw220,pw221,pw222]⟩

private def pw223 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw224 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(7792365/8388608:ℚ), (152697/262144:ℚ), (553583/1048576:ℚ)]

private def mixed_100100 : ℚ := (15951/262144:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 0 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt48 pt18 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw223,pw224,pw169] (by decide +kernel) (gx:=gap2Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw225 := cornerPower qLo qHi (143425/33554432:ℚ) (1758027494,1758027497) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (4337729/33554432:ℚ) (390643559662,390643559674) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (37605311/33554432:ℚ) (11979936701177,11979936701195) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (25022399/33554432:ℚ) (6281199359750,6281199359773) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (339711/8388608:ℚ) (62060098461,62060098466) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (9097473/8388608:ℚ) (11372072397199,11372072397212) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (7000321/8388608:ℚ) (7506999954491,7506999954508) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw229,pw229,pw230,pw231]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(2018599/2097152:ℚ), (1503607/2097152:ℚ), (151313/2097152:ℚ)]

private def mixed_10010100 : ℚ := (-310937/131072:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 0 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt50 pt23 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw38,pw80,pw62] (by decide +kernel) (gx:=gap3Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def box_100101010000 : RayRectangle := box_10010101000.half true false

private def pw232 := cornerPower qLo qHi (113837/33554432:ℚ) (1218956704,1218956707) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (3783853/33554432:ℚ) (314592062002,314592062012) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (33964883/33554432:ℚ) (10194571322769,10194571322774) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (29246291/33554432:ℚ) (8042866735691,8042866735706) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw37,pw145,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (638013/33554432:ℚ) (18724307157,18724307161) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (2210877/33554432:ℚ) (134234941354,134234941361) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (33440707/33554432:ℚ) (9946334631666,9946334631670) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (30819267/33554432:ℚ) (8739189577392,8739189577403) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw49,pw145,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap19Cap : ℚ := 4*(pw240.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw240 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010000 : Fin 3 → ℚ := ![(16288847/16777216:ℚ), (821831/1048576:ℚ), (-102919/65536:ℚ)]

private def mixed_100101010000 : ℚ := (-297431/16384:ℚ)

private def form_100101010000 : CornerBilinear := cornerBilinearOf 0 shift_100101010000 mixed_100101010000

private theorem check_100101010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010000) (cross:=mixed_100101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010000) (ps:=profiles) box_100101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt52 pt26 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw97,pw27,pw52] (by decide +kernel) (gx:=gap6Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_100101010001 : RayRectangle := box_10010101000.half true true

private def pw241 := cornerPower qLo qHi (68097/8388608:ℚ) (4858897640,4858897644) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (854529/8388608:ℚ) (267778493108,267778493118) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (8582655/8388608:ℚ) (10369109468526,10369109468532) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (7271935/8388608:ℚ) (7973868439482,7973868439497) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw37,pw95,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (13063/524288:ℚ) (28738880777,28738880781) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (29447/524288:ℚ) (104221819025,104221819031) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (527609/524288:ℚ) (10100582194132,10100582194136) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (478457/524288:ℚ) (8650360107746,8650360107757) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw49,pw95,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw249.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw249 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010001 : Fin 3 → ℚ := ![(7926257/8388608:ℚ), (140967/262144:ℚ), (24657/262144:ℚ)]

private def mixed_100101010001 : ℚ := (-9867/4096:ℚ)

private def form_100101010001 : CornerBilinear := cornerBilinearOf 0 shift_100101010001 mixed_100101010001

private theorem check_100101010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010001) (cross:=mixed_100101010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010001) (ps:=profiles) box_100101010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw50,pw27,pw52] (by decide +kernel) (gx:=gap6Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_10010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101000 :=
  adaptiveCornerCheck_split box_10010101000 true check_100101010000 check_100101010001

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw250 := cornerPower qLo qHi (69721/4194304:ℚ) (15131503805,15131503809) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (331865/4194304:ℚ) (179411082152,179411082160) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (4386727/4194304:ℚ) (10736832647475,10736832647483) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (3600295/4194304:ℚ) (7850230461359,7850230461375) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw37,pw49,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (1294795/33554432:ℚ) (57488110616,57488110621) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (34356789/33554432:ℚ) (10381639805068,10381639805074) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (30162485/33554432:ℚ) (8445853440313,8445853440326) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw49,pw49,![pw254,pw254,pw255,pw256]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw129.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101001 : Fin 3 → ℚ := ![(8004843/8388608:ℚ), (658315/1048576:ℚ), (-53929/262144:ℚ)]

private def mixed_10010101001 : ℚ := (-173383/32768:ℚ)

private def form_10010101001 : CornerBilinear := cornerBilinearOf 0 shift_10010101001 mixed_10010101001

private theorem check_10010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101001) (cross:=mixed_10010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101001) (ps:=profiles) box_10010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw50,pw40,pw52] (by decide +kernel) (gx:=gap6Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def box_1001010101000 : RayRectangle := box_100101010100.half true false

private def box_10010101010000 : RayRectangle := box_1001010101000.half true false

private def pw257 := cornerPower qLo qHi (256597/16777216:ℚ) (13260221825,13260221828) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (1174101/16777216:ℚ) (147688074373,147688074380) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (16651691/16777216:ℚ) (9881674887550,9881674887554) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (15472043/16777216:ℚ) (8795354142542,8795354142553) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw49,pw240,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (587929/33554432:ℚ) (16448724450,16448724454) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1374361/33554432:ℚ) (63187076436,63187076441) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (33228647/33554432:ℚ) (9846551206683,9846551206687) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (31917927/33554432:ℚ) (9238090221115,9238090221123) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw95,pw240,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap22Cap : ℚ := 4*(pw265.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw265 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010000 : Fin 3 → ℚ := ![(8027339/8388608:ℚ), (293831/524288:ℚ), (95473/65536:ℚ)]

private def mixed_10010101010000 : ℚ := (77861/2048:ℚ)

private def form_10010101010000 : CornerBilinear := cornerBilinearOf 0 shift_10010101010000 mixed_10010101010000

private theorem check_10010101010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010000) (cross:=mixed_10010101010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010000) (ps:=profiles) box_10010101010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt58 pt30 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw115,pw18,pw17] (by decide +kernel) (gx:=gap8Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_10010101010001 : RayRectangle := box_1001010101000.half true true

private def pw266 := cornerPower qLo qHi (738791/33554432:ℚ) (23624101322,23624101326) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (1263079/33554432:ℚ) (55272256920,55272256925) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (33339929/33554432:ℚ) (9898867912687,9898867912691) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (31767065/33554432:ℚ) (9168979538320,9168979538329) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw95,pw145,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw270.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw270 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010001 : Fin 3 → ℚ := ![(16291457/16777216:ℚ), (118899/131072:ℚ), (-45833/131072:ℚ)]

private def mixed_10010101010001 : ℚ := (-26043/4096:ℚ)

private def form_10010101010001 : CornerBilinear := cornerBilinearOf 0 shift_10010101010001 mixed_10010101010001

private theorem check_10010101010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010001) (cross:=mixed_10010101010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010001) (ps:=profiles) box_10010101010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt53 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw115,pw18,pw17] (by decide +kernel) (gx:=gap8Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1001010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101000 :=
  adaptiveCornerCheck_split box_1001010101000 true check_10010101010000 check_10010101010001

private def box_1001010101001 : RayRectangle := box_100101010100.half true true

private def pw271 := cornerPower qLo qHi (155945/4194304:ℚ) (54199766955,54199766960) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (4169431/4194304:ℚ) (9906171945268,9906171945272) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (3907287/4194304:ℚ) (8937325508552,8937325508562) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw95,pw95,![pw271,pw271,pw272,pw273]⟩

private def shift_1001010101001 : Fin 3 → ℚ := ![(8378583/8388608:ℚ), (183565/131072:ℚ), (-557375/262144:ℚ)]

private def mixed_1001010101001 : ℚ := (-155375/4096:ℚ)

private def form_1001010101001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101001 mixed_1001010101001

private theorem check_1001010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101001) (cross:=mixed_1001010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101001) (ps:=profiles) box_1001010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt55 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw115,pw27,pw17] (by decide +kernel) (gx:=gap8Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_100101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_split box_100101010100 true check_1001010101000 check_1001010101001

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def box_10010101010100 : RayRectangle := box_1001010101010.half false false

private def box_100101010101000 : RayRectangle := box_10010101010100.half true false

private def pw274 := cornerPower qLo qHi (21177/1048576:ℚ) (20601925901,20601925905) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (37561/1048576:ℚ) (51093038728,51093038733) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (1027399/1048576:ℚ) (9681797714649,9681797714654) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (1011015/1048576:ℚ) (9438229339850,9438229339857) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw145,pw19,![pw274,pw275,pw276,pw277]⟩

private def pw278 := cornerPower qLo qHi (789799/33554432:ℚ) (26260999892,26260999896) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (1051943/33554432:ℚ) (41361898194,41361898199) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (33026777/33554432:ℚ) (9751908046062,9751908046066) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (32240345/33554432:ℚ) (9386432599966,9386432599973) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw145,pw240,![pw278,pw279,pw280,pw281]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw249.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw249 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101000 : Fin 3 → ℚ := ![(15913969/16777216:ℚ), (76561/262144:ℚ), (1325/65536:ℚ)]

private def mixed_100101010101000 : ℚ := (-16287/2048:ℚ)

private def form_100101010101000 : CornerBilinear := cornerBilinearOf 0 shift_100101010101000 mixed_100101010101000

private theorem check_100101010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101000) (cross:=mixed_100101010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101000) (ps:=profiles) box_100101010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt59 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw96,pw18,pw17] (by decide +kernel) (gx:=gap24Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_100101010101001 : RayRectangle := box_10010101010100.half true true

private def pw282 := cornerPower qLo qHi (907265/33554432:ℚ) (32715522472,32715522476) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (33171455/33554432:ℚ) (9819703510379,9819703510383) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (32122879/33554432:ℚ) (9332286301221,9332286301228) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw145,pw145,![pw282,pw282,pw283,pw284]⟩

private def shift_100101010101001 : Fin 3 → ℚ := ![(15869617/16777216:ℚ), (13439/131072:ℚ), (23501/65536:ℚ)]

private def mixed_100101010101001 : ℚ := (8349/512:ℚ)

private def form_100101010101001 : CornerBilinear := cornerBilinearOf 0 shift_100101010101001 mixed_100101010101001

private theorem check_100101010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101001) (cross:=mixed_100101010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101001) (ps:=profiles) box_100101010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt60 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw96,pw18,pw17] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_10010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010100 :=
  adaptiveCornerCheck_split box_10010101010100 true check_100101010101000 check_100101010101001

private def box_10010101010101 : RayRectangle := box_1001010101010.half false true

private def box_100101010101010 : RayRectangle := box_10010101010101.half true false

private def pw285 := cornerPower qLo qHi (1026841/33554432:ℚ) (39808496792,39808496797) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (764697/33554432:ℚ) (24950467233,24950467237) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (32789735/33554432:ℚ) (9641206381264,9641206381269) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (32527591/33554432:ℚ) (9519325788511,9519325788517) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw19,pw240,![pw285,pw286,pw287,pw288]⟩

private def gap25Cap : ℚ := 4*(pw240.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw240 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101010 : Fin 3 → ℚ := ![(7911377/8388608:ℚ), (-7327/131072:ℚ), (58693/131072:ℚ)]

private def mixed_100101010101010 : ℚ := (9939/512:ℚ)

private def form_100101010101010 : CornerBilinear := cornerBilinearOf 0 shift_100101010101010 mixed_100101010101010

private theorem check_100101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101010) (cross:=mixed_100101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101010) (ps:=profiles) box_100101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt31 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw96,pw18,pw18] (by decide +kernel) (gx:=gap25Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_100101010101011 : RayRectangle := box_10010101010101.half true true

private def box_1001010101010110 : RayRectangle := box_100101010101011.half false false

private def pw289 := cornerPower qLo qHi (224867/8388608:ℚ) (32271022314,32271022319) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (8229277/8388608:ℚ) (9700633233005,9700633233010) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (8098205/8388608:ℚ) (9456888674841,9456888674848) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw240,pw240,![pw289,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (1026637/33554432:ℚ) (39795962596,39795962600) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (764493/33554432:ℚ) (24939918396,24939918400) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (33052083/33554432:ℚ) (9763753813603,9763753813608) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (32265651/33554432:ℚ) (9398112605835,9398112605842) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw240,pw145,![pw292,pw293,pw294,pw295]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw270.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw270 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010110 : Fin 3 → ℚ := ![(15904951/16777216:ℚ), (15553/65536:ℚ), (-725/16384:ℚ)]

private def mixed_1001010101010110 : ℚ := (-9703/1024:ℚ)

private def form_1001010101010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010110 mixed_1001010101010110

private theorem check_1001010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010110) (cross:=mixed_1001010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010110) (ps:=profiles) box_1001010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt64 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw96,pw18,pw17] (by decide +kernel) (gx:=gap26Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_1001010101010111 : RayRectangle := box_100101010101011.half false true

private def pw296 := cornerPower qLo qHi (1151961/33554432:ℚ) (47766146650,47766146655) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (627673/33554432:ℚ) (18245624609,18245624613) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (32926759/33554432:ℚ) (9705141472283,9705141472288) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (32402471/33554432:ℚ) (9461354777150,9461354777156) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw19,pw145,![pw296,pw297,pw298,pw299]⟩

private def gap27Cap : ℚ := 4*(pw265.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw265 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010111 : Fin 3 → ℚ := ![(15875495/16777216:ℚ), (825/65536:ℚ), (93/2048:ℚ)]

private def mixed_1001010101010111 : ℚ := (2049/1024:ℚ)

private def form_1001010101010111 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010111 mixed_1001010101010111

private theorem check_1001010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010111) (cross:=mixed_1001010101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010111) (ps:=profiles) box_1001010101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw18] (by decide +kernel) (gx:=gap27Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_100101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101011 :=
  adaptiveCornerCheck_split box_100101010101011 false check_1001010101010110 check_1001010101010111

private theorem check_10010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101 :=
  adaptiveCornerCheck_split box_10010101010101 true check_100101010101010 check_100101010101011

private theorem check_1001010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_split box_1001010101010 false check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def box_10010101010110 : RayRectangle := box_1001010101011.half false false

private def box_100101010101100 : RayRectangle := box_10010101010110.half true false

private def box_1001010101011000 : RayRectangle := box_100101010101100.half false false

private def pw300 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (992429/33554432:ℚ) (37714849815,37714849819) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1254573/33554432:ℚ) (54683462082,54683462087) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (33348435/33554432:ℚ) (9902871023695,9902871023699) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (31513427/33554432:ℚ) (9053218951218,9053218951227) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw95,pw300,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (49717/2097152:ℚ) (26560596561,26560596565) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (66101/2097152:ℚ) (41715996622,41715996627) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (2080203/2097152:ℚ) (9872207841895,9872207841899) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (1998283/2097152:ℚ) (9263150407634,9263150407642) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw300,pw145,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (989183/33554432:ℚ) (37519521774,37519521778) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (33351681/33554432:ℚ) (9904398820282,9904398820286) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (31778817/33554432:ℚ) (9174356310961,9174356310969) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw300,pw300,![pw309,pw309,pw310,pw311]⟩

private def pw312 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-3/128:ℚ) pw312.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-3/128:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw312 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw249.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw249 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011000 : Fin 3 → ℚ := ![(15839561/16777216:ℚ), (-45463/131072:ℚ), (58571/65536:ℚ)]

private def mixed_1001010101011000 : ℚ := (59927/1024:ℚ)

private def form_1001010101011000 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011000 mixed_1001010101011000

private theorem check_1001010101011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011000) (cross:=mixed_1001010101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011000) (ps:=profiles) box_1001010101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw96,pw18,pw17] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1001010101011001 : RayRectangle := box_100101010101100.half false true

private def pw313 := cornerPower qLo qHi (1032309/33554432:ℚ) (40145004843,40145004847) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (770165/33554432:ℚ) (25233830294,25233830298) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (33308555/33554432:ℚ) (9884107782864,9884107782867) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (31997835/33554432:ℚ) (9274774041325,9274774041333) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw145,pw300,![pw313,pw314,pw315,pw316]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-3/128:ℚ) (-1/64:ℚ) pw249.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-3/128:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw249 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011001 : Fin 3 → ℚ := ![(15621785/16777216:ℚ), (-118055/131072:ℚ), (71681/65536:ℚ)]

private def mixed_1001010101011001 : ℚ := (68667/1024:ℚ)

private def form_1001010101011001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011001 mixed_1001010101011001

private theorem check_1001010101011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011001) (cross:=mixed_1001010101011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011001) (ps:=profiles) box_1001010101011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt71 pt64 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw96,pw18,pw17] (by decide +kernel) (gx:=gap30Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_100101010101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101100 :=
  adaptiveCornerCheck_split box_100101010101100 false check_1001010101011000 check_1001010101011001

private def box_100101010101101 : RayRectangle := box_10010101010110.half true true

private def pw317 := cornerPower qLo qHi (1256313/33554432:ℚ) (54803717432,54803717437) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (732025/33554432:ℚ) (23282107439,23282107443) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (33346695/33554432:ℚ) (9902052092760,9902052092763) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (31773831/33554432:ℚ) (9172074975179,9172074975187) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw145,pw95,![pw317,pw318,pw319,pw320]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw312.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw312 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101101 : Fin 3 → ℚ := ![(8141829/8388608:ℚ), (128883/262144:ℚ), (-61805/131072:ℚ)]

private def mixed_100101010101101 : ℚ := (31127/2048:ℚ)

private def form_100101010101101 : CornerBilinear := cornerBilinearOf 0 shift_100101010101101 mixed_100101010101101

private theorem check_100101010101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101101) (cross:=mixed_100101010101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101101) (ps:=profiles) box_100101010101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt61 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw96,pw18,pw17] (by decide +kernel) (gx:=gap24Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_10010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010110 :=
  adaptiveCornerCheck_split box_10010101010110 true check_100101010101100 check_100101010101101

private def box_10010101010111 : RayRectangle := box_1001010101011.half false true

private def box_100101010101110 : RayRectangle := box_10010101010111.half false false

private def box_1001010101011100 : RayRectangle := box_100101010101110.half true false

private def pw321 := cornerPower qLo qHi (1159617/33554432:ℚ) (48270280615,48270280619) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (635329/33554432:ℚ) (18599613969,18599613973) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (33181247/33554432:ℚ) (9824298258865,9824298258869) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (32132671/33554432:ℚ) (9336795534519,9336795534526) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw240,pw300,![pw321,pw322,pw323,pw324]⟩

private def shift_1001010101011100 : Fin 3 → ℚ := ![(15913039/16777216:ℚ), (6893/32768:ℚ), (-2461/32768:ℚ)]

private def mixed_1001010101011100 : ℚ := (-31/4:ℚ)

private def form_1001010101011100 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011100 mixed_1001010101011100

private theorem check_1001010101011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011100) (cross:=mixed_1001010101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011100) (ps:=profiles) box_1001010101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt72 pt67 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap26Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1001010101011101 : RayRectangle := box_100101010101110.half true true

private def box_10010101010111010 : RayRectangle := box_1001010101011101.half false false

private def box_100101010101110100 : RayRectangle := box_10010101010111010.half true false

private def box_1001010101011101000 : RayRectangle := box_100101010101110100.half false false

private def pw325 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (1125053/33554432:ℚ) (46009858109,46009858114) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (731837/33554432:ℚ) (23272631099,23272631103) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (33346883/33554432:ℚ) (9902140573748,9902140573752) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (31905091/33554432:ℚ) (9232202528433,9232202528441) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw145,pw325,![pw326,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (7/512:ℚ) (11100880060,11100880063) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (1063371/33554432:ℚ) (42076350381,42076350385) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (735691/33554432:ℚ) (23467180435,23467180439) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (33277493/33554432:ℚ) (9869502445269,9869502445273) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (32032309/33554432:ℚ) (9290616778695,9290616778702) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw330,pw300,![pw331,pw332,pw333,pw334]⟩

private def pw335 := cornerPower qLo qHi (1129825/33554432:ℚ) (46319554017,46319554022) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (671073/33554432:ℚ) (20285242834,20285242838) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (33342111/33554432:ℚ) (9899894752998,9899894753002) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (31965855/33554432:ℚ) (9260086361195,9260086361202) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw330,pw325,![pw335,pw336,pw337,pw338]⟩

private def pw339 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw340 := cornerPower (2-qHi) (2-qLo) (512/7:ℚ) (59388349037068,59388349039789) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-7/512:ℚ) pw340.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-7/512:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw340 (B:=(7/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw341 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw312.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw312 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011101000 : Fin 3 → ℚ := ![(14790955/16777216:ℚ), (-78017/16384:ℚ), (22889/8192:ℚ)]

private def mixed_1001010101011101000 : ℚ := (13145/64:ℚ)

private def form_1001010101011101000 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011101000 mixed_1001010101011101000

private theorem check_1001010101011101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011101000) (cross:=mixed_1001010101011101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011101000) (ps:=profiles) box_1001010101011101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1001010101011101001 : RayRectangle := box_100101010101110100.half false true

private def pw342 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (1094937/33554432:ℚ) (44073133902,44073133907) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (701721/33554432:ℚ) (21773091401,21773091405) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (33245927/33554432:ℚ) (9854668294822,9854668294825) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (32066279/33554432:ℚ) (9306237659046,9306237659054) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw342,pw300,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (581207/16777216:ℚ) (48454944887,48454944891) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (319063/16777216:ℚ) (18729563651,18729563655) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (16654761/16777216:ℚ) (9884562593731,9884562593735) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (15999401/16777216:ℚ) (9275218296042,9275218296049) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw342,pw325,![pw347,pw348,pw349,pw350]⟩

private def pw351 := cornerPower (2-qHi) (2-qLo) (256/3:ℚ) (63312094398086,63312094401090) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-7/512:ℚ) (-3/256:ℚ) pw351.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-7/512:ℚ):ℝ) ((-3/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw351 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011101001 : Fin 3 → ℚ := ![(15934573/16777216:ℚ), (1835/8192:ℚ), (-8079/65536:ℚ)]

private def mixed_1001010101011101001 : ℚ := (-1023/128:ℚ)

private def form_1001010101011101001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011101001 mixed_1001010101011101001

private theorem check_1001010101011101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011101001) (cross:=mixed_1001010101011101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011101001) (ps:=profiles) box_1001010101011101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt77 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_100101010101110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101110100 :=
  adaptiveCornerCheck_split box_100101010101110100 false check_1001010101011101000 check_1001010101011101001

private def box_100101010101110101 : RayRectangle := box_10010101010111010.half true true

private def pw352 := cornerPower qLo qHi (314731/8388608:ℚ) (54984352416,54984352421) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (150891/8388608:ℚ) (17147402179,17147402183) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (8336021/8388608:ℚ) (9900823272602,9900823272606) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (7975573/8388608:ℚ) (9230918850482,9230918850490) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw342,pw95,![pw352,pw353,pw354,pw355]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-3/256:ℚ) pw351.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-3/256:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw351 (B:=(3/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw356 := cornerPower (2-qHi) (2-qLo) (256/7:ℚ) (44541261777816,44541261779528) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (1/32:ℚ) pw356.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw356 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101110101 : Fin 3 → ℚ := ![(15448539/16777216:ℚ), (-215075/65536:ℚ), (18319/16384:ℚ)]

private def mixed_100101010101110101 : ℚ := (17375/128:ℚ)

private def form_100101010101110101 : CornerBilinear := cornerBilinearOf 0 shift_100101010101110101 mixed_100101010101110101

private theorem check_100101010101110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101110101) (cross:=mixed_100101010101110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101110101) (ps:=profiles) box_100101010101110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt73 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_10010101010111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111010 :=
  adaptiveCornerCheck_split box_10010101010111010 true check_100101010101110100 check_100101010101110101

private def box_10010101010111011 : RayRectangle := box_1001010101011101.half false true

private def box_100101010101110110 : RayRectangle := box_10010101010111011.half true false

private def pw357 := cornerPower qLo qHi (614595/16777216:ℚ) (52940302665,52940302669) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (286915/16777216:ℚ) (15827930415,15827930418) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (16621373/16777216:ℚ) (9853173870007,9853173870011) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (16031549/16777216:ℚ) (9304774486204,9304774486211) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw240,pw325,![pw357,pw358,pw359,pw360]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (-3/256:ℚ) (-1/128:ℚ) pw270.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-3/256:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw270 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010101110110 : Fin 3 → ℚ := ![(15930829/16777216:ℚ), (1679/8192:ℚ), (-8229/65536:ℚ)]

private def mixed_100101010101110110 : ℚ := (-131/16:ℚ)

private def form_100101010101110110 : CornerBilinear := cornerBilinearOf 0 shift_100101010101110110 mixed_100101010101110110

private theorem check_100101010101110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101110110) (cross:=mixed_100101010101110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101110110) (ps:=profiles) box_100101010101110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt79 pt74 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap37Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_100101010101110111 : RayRectangle := box_10010101010111011.half true true

private def box_1001010101011101110 : RayRectangle := box_100101010101110111.half false false

private def pw361 := cornerPower qLo qHi (5/512:ℚ) (6512533247,6512533250) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (298883/8388608:ℚ) (50661172618,50661172623) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (151427/8388608:ℚ) (17244044987,17244044990) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (8319101/8388608:ℚ) (9868990542625,9868990542629) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (8007805/8388608:ℚ) (9290116169463,9290116169470) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw361,pw325,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower qLo qHi (633073/16777216:ℚ) (55485128496,55485128501) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (272625/16777216:ℚ) (14596799998,14596800001) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (16668431/16777216:ℚ) (9897424661442,9897424661446) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (15980303/16777216:ℚ) (9257676436804,9257676436812) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw361,pw95,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower (2-qHi) (2-qLo) (512/5:ℚ) (68288860636171,68288860639544) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (-3/256:ℚ) (-5/512:ℚ) pw370.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-3/256:ℚ):ℝ) ((-5/512:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw370 (B:=(5/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011101110 : Fin 3 → ℚ := ![(117219/131072:ℚ), (-90811/16384:ℚ), (62201/32768:ℚ)]

private def mixed_1001010101011101110 : ℚ := (3237/16:ℚ)

private def form_1001010101011101110 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011101110 mixed_1001010101011101110

private theorem check_1001010101011101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011101110) (cross:=mixed_1001010101011101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011101110) (ps:=profiles) box_1001010101011101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt80 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap38Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_1001010101011101111 : RayRectangle := box_100101010101110111.half false true

private def pw371 := cornerPower qLo qHi (40653/1048576:ℚ) (57918037658,57918037663) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (16077/1048576:ℚ) (13312270065,13312270069) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (1040691/1048576:ℚ) (9881077632142,9881077632146) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (999731/1048576:ℚ) (9271814228228,9271814228235) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw240,pw95,![pw371,pw372,pw373,pw374]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (-5/512:ℚ) (-1/128:ℚ) pw270.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-5/512:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw270 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011101111 : Fin 3 → ℚ := ![(1993239/2097152:ℚ), (3377/16384:ℚ), (-5269/32768:ℚ)]

private def mixed_1001010101011101111 : ℚ := (-273/32:ℚ)

private def form_1001010101011101111 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011101111 mixed_1001010101011101111

private theorem check_1001010101011101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011101111) (cross:=mixed_1001010101011101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011101111) (ps:=profiles) box_1001010101011101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt83 pt81 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap39Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_100101010101110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101110111 :=
  adaptiveCornerCheck_split box_100101010101110111 false check_1001010101011101110 check_1001010101011101111

private theorem check_10010101010111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111011 :=
  adaptiveCornerCheck_split box_10010101010111011 true check_100101010101110110 check_100101010101110111

private theorem check_1001010101011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011101 :=
  adaptiveCornerCheck_split box_1001010101011101 false check_10010101010111010 check_10010101010111011

private theorem check_100101010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101110 :=
  adaptiveCornerCheck_split box_100101010101110 true check_1001010101011100 check_1001010101011101

private def box_100101010101111 : RayRectangle := box_10010101010111.half false true

private def box_1001010101011110 : RayRectangle := box_100101010101111.half false false

private def box_10010101010111100 : RayRectangle := box_1001010101011110.half true false

private def pw375 := cornerPower qLo qHi (271675/8388608:ℚ) (43548791189,43548791193) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (173371/8388608:ℚ) (21369401725,21369401729) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (8248005/8388608:ℚ) (9735646907094,9735646907099) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (8084165/8388608:ℚ) (9430915485661,9430915485667) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw265,pw145,![pw375,pw376,pw377,pw378]⟩

private def pw379 := cornerPower qLo qHi (613211/16777216:ℚ) (52751474725,52751474730) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (285531/16777216:ℚ) (15707089948,15707089952) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (16557221/16777216:ℚ) (9792966778964,9792966778968) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (16098469/16777216:ℚ) (9366410548904,9366410548911) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw265,pw300,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw383.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw383 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010111100 : Fin 3 → ℚ := ![(15923381/16777216:ℚ), (18957/65536:ℚ), (-481/4096:ℚ)]

private def mixed_10010101010111100 : ℚ := (-3371/256:ℚ)

private def form_10010101010111100 : CornerBilinear := cornerBilinearOf 0 shift_10010101010111100 mixed_10010101010111100

private theorem check_10010101010111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111100) (cross:=mixed_10010101010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111100) (ps:=profiles) box_10010101010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt74 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap40Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_10010101010111101 : RayRectangle := box_1001010101011110.half true true

private def pw384 := cornerPower qLo qHi (1372127/33554432:ℚ) (63024363145,63024363150) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (454623/33554432:ℚ) (10942938252,10942938256) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (33230881/33554432:ℚ) (9847600464433,9847600464437) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (32051233/33554432:ℚ) (9299317660358,9299317660366) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw265,pw95,![pw384,pw385,pw386,pw387]⟩

private def shift_10010101010111101 : Fin 3 → ℚ := ![(7967191/8388608:ℚ), (12009/65536:ℚ), (-19059/131072:ℚ)]

private def mixed_10010101010111101 : ℚ := (-2213/256:ℚ)

private def form_10010101010111101 : CornerBilinear := cornerBilinearOf 0 shift_10010101010111101 mixed_10010101010111101

private theorem check_10010101010111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010111101) (cross:=mixed_10010101010111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010111101) (ps:=profiles) box_10010101010111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt84 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap40Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_1001010101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011110 :=
  adaptiveCornerCheck_split box_1001010101011110 true check_10010101010111100 check_10010101010111101

private def box_1001010101011111 : RayRectangle := box_100101010101111.half false true

private def pw388 := cornerPower qLo qHi (11295/262144:ℚ) (68468390290,68468390295) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (3103/262144:ℚ) (8834064991,8834064994) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (259041/262144:ℚ) (9813038500208,9813038500212) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (250849/262144:ℚ) (9325745382109,9325745382117) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw19,pw95,![pw388,pw389,pw390,pw391]⟩

private def gap41Cap : ℚ := 4*(pw341.cert.values.hi)

private theorem gap41 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_uniform pw341 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011111 : Fin 3 → ℚ := ![(7959527/8388608:ℚ), (8647/65536:ℚ), (-31655/262144:ℚ)]

private def mixed_1001010101011111 : ℚ := (-2093/256:ℚ)

private def form_1001010101011111 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011111 mixed_1001010101011111

private theorem check_1001010101011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011111) (cross:=mixed_1001010101011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011111) (ps:=profiles) box_1001010101011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt87 pt68 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap41Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_100101010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101111 :=
  adaptiveCornerCheck_split box_100101010101111 false check_1001010101011110 check_1001010101011111

private theorem check_10010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010111 :=
  adaptiveCornerCheck_split box_10010101010111 false check_100101010101110 check_100101010101111

private theorem check_1001010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_split box_1001010101011 false check_10010101010110 check_10010101010111

private theorem check_100101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw392 := cornerPower qLo qHi (892341/16777216:ℚ) (95600054496,95600054502) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (368053/16777216:ℚ) (23488165205,23488165209) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (16933451/16777216:ℚ) (10147998456054,10147998456058) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (15360587/16777216:ℚ) (8695144112102,8695144112113) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw95,pw49,![pw392,pw393,pw394,pw395]⟩

private def shift_100101010110 : Fin 3 → ℚ := ![(15733609/16777216:ℚ), (191119/524288:ℚ), (-91193/524288:ℚ)]

private def mixed_100101010110 : ℚ := (-78359/16384:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 0 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt61 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw96,pw27,pw52] (by decide +kernel) (gx:=gap8Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def box_1001010101110 : RayRectangle := box_100101010111.half false false

private def box_10010101011100 : RayRectangle := box_1001010101110.half true false

private def box_100101010111000 : RayRectangle := box_10010101011100.half false false

private def pw396 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (756083/16777216:ℚ) (73519417913,73519417918) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (493939/16777216:ℚ) (37441098943,37441098948) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (16807565/16777216:ℚ) (10028686207805,10028686207808) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (15496845/16777216:ℚ) (8817711212690,8817711212700) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw95,pw396,![pw397,pw398,pw399,pw400]⟩

private def pw401 := cornerPower qLo qHi (625841/16777216:ℚ) (54483874163,54483874168) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (494769/16777216:ℚ) (37540865664,37540865668) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (16675663/16777216:ℚ) (9904231728002,9904231728006) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (15758159/16777216:ℚ) (9054535345919,9054535345928) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw300,pw95,![pw401,pw402,pw403,pw404]⟩

private def pw405 := cornerPower qLo qHi (818769/16777216:ℚ) (83412080258,83412080264) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (425553/16777216:ℚ) (29564487202,29564487206) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (16744879/16777216:ℚ) (9969468098035,9969468098038) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (15565231/16777216:ℚ) (8879464291120,8879464291130) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw300,pw396,![pw405,pw406,pw407,pw408]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw129.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010111000 : Fin 3 → ℚ := ![(4253095/4194304:ℚ), (184725/65536:ℚ), (-243731/131072:ℚ)]

private def mixed_100101010111000 : ℚ := (-60625/1024:ℚ)

private def form_100101010111000 : CornerBilinear := cornerBilinearOf 0 shift_100101010111000 mixed_100101010111000

private theorem check_100101010111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111000) (cross:=mixed_100101010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111000) (ps:=profiles) box_100101010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt90 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw96,pw27,pw17] (by decide +kernel) (gx:=gap28Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_100101010111001 : RayRectangle := box_10010101011100.half false true

private def pw409 := cornerPower qLo qHi (1769151/33554432:ℚ) (94284806779,94284806785) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (720575/33554432:ℚ) (22707561027,22707561031) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (33358145/33554432:ℚ) (9907441493755,9907441493759) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (31260993/33554432:ℚ) (8938547739212,8938547739221) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw145,pw396,![pw409,pw410,pw411,pw412]⟩

private def shift_100101010111001 : Fin 3 → ℚ := ![(17045245/16777216:ℚ), (380405/131072:ℚ), (-252329/131072:ℚ)]

private def mixed_100101010111001 : ℚ := (-63491/1024:ℚ)

private def form_100101010111001 : CornerBilinear := cornerBilinearOf 0 shift_100101010111001 mixed_100101010111001

private theorem check_100101010111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111001) (cross:=mixed_100101010111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111001) (ps:=profiles) box_100101010111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt92 pt73 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap30Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_10010101011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011100 :=
  adaptiveCornerCheck_split box_10010101011100 false check_100101010111000 check_100101010111001

private def box_10010101011101 : RayRectangle := box_1001010101110.half true true

private def pw413 := cornerPower qLo qHi (2067721/33554432:ℚ) (120722029570,120722029577) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (494857/33554432:ℚ) (12517149694,12517149697) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (33583863/33554432:ℚ) (10013905464613,10013905464616) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (30962423/33554432:ℚ) (8803616390173,8803616390183) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw145,pw49,![pw413,pw414,pw415,pw416]⟩

private def pw417 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw417.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw417 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011101 : Fin 3 → ℚ := ![(1965619/2097152:ℚ), (83321/262144:ℚ), (-3905/16384:ℚ)]

private def mixed_10010101011101 : ℚ := (-13027/2048:ℚ)

private def form_10010101011101 : CornerBilinear := cornerBilinearOf 0 shift_10010101011101 mixed_10010101011101

private theorem check_10010101011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011101) (cross:=mixed_10010101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011101) (ps:=profiles) box_10010101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt89 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw27,pw52] (by decide +kernel) (gx:=gap24Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_1001010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_split box_1001010101110 true check_10010101011100 check_10010101011101

private def box_1001010101111 : RayRectangle := box_100101010111.half false true

private def box_10010101011110 : RayRectangle := box_1001010101111.half false false

private def box_100101010111100 : RayRectangle := box_10010101011110.half true false

private def box_1001010101111000 : RayRectangle := box_100101010111100.half true false

private def box_10010101011110000 : RayRectangle := box_1001010101111000.half false false

private def pw418 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (379719/8388608:ℚ) (74037152331,74037152336) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (183111/8388608:ℚ) (23303232700,23303232704) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (8336569/8388608:ℚ) (9901854894159,9901854894163) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (7877817/8388608:ℚ) (9052235913184,9052235913193) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw145,pw418,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (1521491/33554432:ℚ) (74239285067,74239285073) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (603987/33554432:ℚ) (17166453424,17166453428) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (33343661/33554432:ℚ) (9900624200563,9900624200567) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (31639725/33554432:ℚ) (9110793607191,9110793607200) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw342,pw418,![pw423,pw424,pw425,pw426]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw129.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011110000 : Fin 3 → ℚ := ![(16560775/16777216:ℚ), (62941/65536:ℚ), (-131507/131072:ℚ)]

private def mixed_10010101011110000 : ℚ := (-1/128:ℚ)

private def form_10010101011110000 : CornerBilinear := cornerBilinearOf 0 shift_10010101011110000 mixed_10010101011110000

private theorem check_10010101011110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011110000) (cross:=mixed_10010101011110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011110000) (ps:=profiles) box_10010101011110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt95 pt80 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap35Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_10010101011110001 : RayRectangle := box_1001010101111000.half false true

private def pw427 := cornerPower qLo qHi (1524417/33554432:ℚ) (74465698324,74465698330) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (475841/33554432:ℚ) (11763397661,11763397665) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (33340735/33554432:ℚ) (9899247208425,9899247208429) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (31767871/33554432:ℚ) (9169348262118,9169348262126) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw240,pw418,![pw427,pw428,pw429,pw430]⟩

private def shift_10010101011110001 : Fin 3 → ℚ := ![(3993523/4194304:ℚ), (-33155/16384:ℚ), (-14357/131072:ℚ)]

private def mixed_10010101011110001 : ℚ := (19523/256:ℚ)

private def form_10010101011110001 : CornerBilinear := cornerBilinearOf 0 shift_10010101011110001 mixed_10010101011110001

private theorem check_10010101011110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011110001) (cross:=mixed_10010101011110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011110001) (ps:=profiles) box_10010101011110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt96 pt84 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap37Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_1001010101111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101111000 :=
  adaptiveCornerCheck_split box_1001010101111000 false check_10010101011110000 check_10010101011110001

private def box_1001010101111001 : RayRectangle := box_100101010111100.half true true

private def pw431 := cornerPower qLo qHi (893521/16777216:ℚ) (95800499944,95800499950) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (238161/16777216:ℚ) (11782249918,11782249922) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (16670127/16777216:ℚ) (9899020853872,9899020853875) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (15752623/16777216:ℚ) (9049494178344,9049494178353) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw240,pw396,![pw431,pw432,pw433,pw434]⟩

private def pw435 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw435.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw435 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101111001 : Fin 3 → ℚ := ![(16622133/16777216:ℚ), (187281/131072:ℚ), (-143903/131072:ℚ)]

private def mixed_1001010101111001 : ℚ := (-6175/512:ℚ)

private def form_1001010101111001 : CornerBilinear := cornerBilinearOf 0 shift_1001010101111001 mixed_1001010101111001

private theorem check_1001010101111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101111001) (cross:=mixed_1001010101111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101111001) (ps:=profiles) box_1001010101111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt93 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap26Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_100101010111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111100 :=
  adaptiveCornerCheck_split box_100101010111100 true check_1001010101111000 check_1001010101111001

private def box_100101010111101 : RayRectangle := box_10010101011110.half true true

private def pw436 := cornerPower qLo qHi (2220697/33554432:ℚ) (135181167530,135181167537) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (385689/33554432:ℚ) (8432283467,8432283471) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (33430887/33554432:ℚ) (9941705699771,9941705699775) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (31071591/33554432:ℚ) (8852864314176,8852864314186) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw240,pw49,![pw436,pw437,pw438,pw439]⟩

private def shift_100101010111101 : Fin 3 → ℚ := ![(16678503/16777216:ℚ), (129609/32768:ℚ), (-76649/65536:ℚ)]

private def mixed_100101010111101 : ℚ := (-135085/2048:ℚ)

private def form_100101010111101 : CornerBilinear := cornerBilinearOf 0 shift_100101010111101 mixed_100101010111101

private theorem check_100101010111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111101) (cross:=mixed_100101010111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111101) (ps:=profiles) box_100101010111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt94 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw129,pw27,pw17] (by decide +kernel) (gx:=gap26Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_10010101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_split box_10010101011110 true check_100101010111100 check_100101010111101

private def box_10010101011111 : RayRectangle := box_1001010101111.half false true

private def box_100101010111110 : RayRectangle := box_10010101011111.half true false

private def box_1001010101111100 : RayRectangle := box_100101010111110.half false false

private def box_10010101011111000 : RayRectangle := box_1001010101111100.half true false

private def pw440 := cornerPower qLo qHi (1527849/33554432:ℚ) (74731589880,74731589885) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (348201/33554432:ℚ) (7170697295,7170697299) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (33337303/33554432:ℚ) (9897632179909,9897632179912) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (31895511/33554432:ℚ) (9227809220019,9227809220027) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw265,pw418,![pw440,pw441,pw442,pw443]⟩

private def shift_10010101011111000 : Fin 3 → ℚ := ![(7842775/8388608:ℚ), (-276891/65536:ℚ), (43149/131072:ℚ)]

private def mixed_10010101011111000 : ℚ := (67799/512:ℚ)

private def form_10010101011111000 : CornerBilinear := cornerBilinearOf 0 shift_10010101011111000 mixed_10010101011111000

private theorem check_10010101011111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011111000) (cross:=mixed_10010101011111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011111000) (ps:=profiles) box_10010101011111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt97 pt87 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap40Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_10010101011111001 : RayRectangle := box_1001010101111100.half true true

private def pw444 := cornerPower qLo qHi (1790481/33554432:ℚ) (96092867039,96092867045) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (348689/33554432:ℚ) (7186632151,7186632155) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (33336815/33554432:ℚ) (9897402545057,9897402545060) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (31632879/33554432:ℚ) (9107669313093,9107669313101) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw265,pw396,![pw444,pw445,pw446,pw447]⟩

private def shift_10010101011111001 : Fin 3 → ℚ := ![(8279565/8388608:ℚ), (62139/65536:ℚ), (-131567/131072:ℚ)]

private def mixed_10010101011111001 : ℚ := (-7/512:ℚ)

private def form_10010101011111001 : CornerBilinear := cornerBilinearOf 0 shift_10010101011111001 mixed_10010101011111001

private theorem check_10010101011111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011111001) (cross:=mixed_10010101011111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011111001) (ps:=profiles) box_10010101011111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt98 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap40Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_1001010101111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101111100 :=
  adaptiveCornerCheck_split box_1001010101111100 true check_10010101011111000 check_10010101011111001

private def box_1001010101111101 : RayRectangle := box_100101010111110.half false true

private def pw448 := cornerPower qLo qHi (897555/16777216:ℚ) (96486921060,96486921066) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (111123/16777216:ℚ) (3519653782,3519653785) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (16666093/16777216:ℚ) (9895224405697,9895224405701) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (15879661/16777216:ℚ) (9165437598324,9165437598333) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw19,pw396,![pw448,pw449,pw450,pw451]⟩

private def shift_1001010101111101 : Fin 3 → ℚ := ![(4007539/4194304:ℚ), (-146105/65536:ℚ), (-43603/131072:ℚ)]

private def mixed_1001010101111101 : ℚ := (17251/256:ℚ)

private def form_1001010101111101 : CornerBilinear := cornerBilinearOf 0 shift_1001010101111101 mixed_1001010101111101

private theorem check_1001010101111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101111101) (cross:=mixed_1001010101111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101111101) (ps:=profiles) box_1001010101111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt101 pt88 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_100101010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111110 :=
  adaptiveCornerCheck_split box_100101010111110 false check_1001010101111100 check_1001010101111101

private def box_100101010111111 : RayRectangle := box_10010101011111.half true true

private def pw452 := cornerPower qLo qHi (2320539/33554432:ℚ) (144940010603,144940010610) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (223387/33554432:ℚ) (3548336599,3548336602) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (33331045/33554432:ℚ) (9894687544347,9894687544351) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (31233893/33554432:ℚ) (8926269323467,8926269323477) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw19,pw49,![pw452,pw453,pw454,pw455]⟩

private def shift_100101010111111 : Fin 3 → ℚ := ![(16558393/16777216:ℚ), (199163/65536:ℚ), (-263285/262144:ℚ)]

private def mixed_100101010111111 : ℚ := (-45887/1024:ℚ)

private def form_100101010111111 : CornerBilinear := cornerBilinearOf 0 shift_100101010111111 mixed_100101010111111

private theorem check_100101010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111111) (cross:=mixed_100101010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111111) (ps:=profiles) box_100101010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt99 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw129,pw18,pw17] (by decide +kernel) (gx:=gap27Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_10010101011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011111 :=
  adaptiveCornerCheck_split box_10010101011111 true check_100101010111110 check_100101010111111

private theorem check_1001010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_split box_1001010101111 false check_10010101011110 check_10010101011111

private theorem check_100101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_split box_100101010111 false check_1001010101110 check_1001010101111

private theorem check_10010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw456 := cornerPower qLo qHi (1238065/16777216:ℚ) (160642248989,160642248996) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (189489/16777216:ℚ) (8200920978,8200920982) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (17636303/16777216:ℚ) (10823659489169,10823659489177) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (14490575/16777216:ℚ) (7927605993925,7927605993940) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw49,pw37,![pw456,pw457,pw458,pw459]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(4076747/4194304:ℚ), (21619/32768:ℚ), (-256509/524288:ℚ)]

private def mixed_1001010110 : ℚ := (-380259/65536:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt51 pt57 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw41,pw116] (by decide +kernel) (gx:=gap6Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw460 := cornerPower qLo qHi (1607589/16777216:ℚ) (243021432000,243021432009) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (34725/16777216:ℚ) (556977419,556977422) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (17266779/16777216:ℚ) (10466427157920,10466427157926) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (14645339/16777216:ℚ) (8062222376754,8062222376769) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw95,pw37,![pw460,pw461,pw462,pw463]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(505697/524288:ℚ), (141781/262144:ℚ), (-631081/1048576:ℚ)]

private def mixed_10010101110 : ℚ := (-249161/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 0 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt104 pt89 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw96,pw40,pw52] (by decide +kernel) (gx:=gap8Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half false false

private def pw464 := cornerPower qLo qHi (3651367/33554432:ℚ) (297313404712,297313404722) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (18649/33554432:ℚ) (69310259,69310262) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (34097369/33554432:ℚ) (10257670362754,10257670362758) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (29378777/33554432:ℚ) (8100690149823,8100690149838) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw145,pw37,![pw464,pw465,pw466,pw467]⟩

private def shift_100101011110 : Fin 3 → ℚ := ![(4040813/4194304:ℚ), (132255/262144:ℚ), (-172055/262144:ℚ)]

private def mixed_100101011110 : ℚ := (-76575/8192:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 0 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt105 pt94 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw129,pw27,pw52] (by decide +kernel) (gx:=gap24Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half false true

private def box_1001010111110 : RayRectangle := box_100101011111.half true false

private def pw468 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (2759293/33554432:ℚ) (190717985234,190717985242) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (137853/33554432:ℚ) (1651013478,1651013482) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (33940867/33554432:ℚ) (10183148625206,10183148625210) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (30270851/33554432:ℚ) (8493997682081,8493997682093) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw145,pw468,![pw469,pw470,pw471,pw472]⟩

private def pw473 := cornerPower qLo qHi (3165955/33554432:ℚ) (237150954468,237150954477) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (20227/33554432:ℚ) (78833088,78833091) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (33534205/33554432:ℚ) (9990447347262,9990447347265) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (30388477/33554432:ℚ) (8546370129198,8546370129210) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw19,pw468,![pw473,pw474,pw475,pw476]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw96.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw96 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111110 : Fin 3 → ℚ := ![(16147509/16777216:ℚ), (158507/131072:ℚ), (-40141/65536:ℚ)]

private def mixed_1001010111110 : ℚ := (-38461/2048:ℚ)

private def form_1001010111110 : CornerBilinear := cornerBilinearOf 0 shift_1001010111110 mixed_1001010111110

private theorem check_1001010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111110) (cross:=mixed_1001010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111110) (ps:=profiles) box_1001010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt107 pt103 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw129,pw27,pw52] (by decide +kernel) (gx:=gap25Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1001010111111 : RayRectangle := box_100101011111.half true true

private def pw477 := cornerPower qLo qHi (4070525/33554432:ℚ) (353196751655,353196751666) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (123779/33554432:ℚ) (1391948310,1391948313) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (33678211/33554432:ℚ) (10058530758722,10058530758725) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (29483907/33554432:ℚ) (8146682758702,8146682758716) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw19,pw37,![pw477,pw478,pw479,pw480]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw115.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111111 : Fin 3 → ℚ := ![(16324971/16777216:ℚ), (-53515/131072:ℚ), (-190141/262144:ℚ)]

private def mixed_1001010111111 : ℚ := (-781/512:ℚ)

private def form_1001010111111 : CornerBilinear := cornerBilinearOf 0 shift_1001010111111 mixed_1001010111111

private theorem check_1001010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111111) (cross:=mixed_1001010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111111) (ps:=profiles) box_1001010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt106 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw129,pw27,pw116] (by decide +kernel) (gx:=gap25Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_100101011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 true check_1001010111110 check_1001010111111

private theorem check_10010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 false check_100101011110 check_100101011111

private theorem check_1001010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 false check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw481 := cornerPower qLo qHi (4184759/33554432:ℚ) (369035368108,369035368119) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (9545/33554432:ℚ) (23975309,23975312) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (37758281/33554432:ℚ) (12057266468045,12057266468063) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (25175369/33554432:ℚ) (6342169062262,6342169062285) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw481,pw482,pw483,pw484]⟩

private def shift_10010110 : Fin 3 → ℚ := ![(9256549/8388608:ℚ), (2365963/2097152:ℚ), (-2212993/2097152:ℚ)]

private def mixed_10010110 : ℚ := (-742115/131072:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 0 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt49 pt51 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw97,pw63,pw98] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def pw485 := cornerPower qLo qHi (1776319/8388608:ℚ) (854018959660,854018959678) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (320833/8388608:ℚ) (56683534919,56683534924) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (8709441/8388608:ℚ) (10612934721638,10612934721646) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (6612289/8388608:ℚ) (6858245522971,6858245522992) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw485,pw486,pw487,pw488]⟩

private def shift_10010111 : Fin 3 → ℚ := ![(7870721/8388608:ℚ), (-405693/2097152:ℚ), (-937599/2097152:ℚ)]

private def mixed_10010111 : ℚ := (-52209/65536:ℚ)

private def form_10010111 : CornerBilinear := cornerBilinearOf 0 shift_10010111 mixed_10010111

private theorem check_10010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111) (cross:=mixed_10010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111) (ps:=profiles) box_10010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt110 pt109 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw96,pw53,pw116] (by decide +kernel) (gx:=gap4Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw489 := cornerPower qLo qHi (1855197/8388608:ℚ) (914901383204,914901383221) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (241955/8388608:ℚ) (36243372131,36243372136) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (10727715/8388608:ℚ) (14767312238276,14767312238318) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (4436259/8388608:ℚ) (3643205418449,3643205418477) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw489,pw490,pw491,pw492]⟩

private def pw493 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(23544463/16777216:ℚ), (6510983/4194304:ℚ), (-5745401/4194304:ℚ)]

private def mixed_100110 : ℚ := (-4004027/1048576:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 0 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt47 pt49 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw38,pw493,pw73] (by decide +kernel) (gx:=gap2Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw494 := cornerPower qLo qHi (12223315/33554432:ℚ) (2017889770138,2017889770163) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (4553901/33554432:ℚ) (421946053881,421946053893) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (38108333/33554432:ℚ) (12234915447868,12234915447887) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (21331117/33554432:ℚ) (4877309907071,4877309907098) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw494,pw495,pw496,pw497]⟩

private def pw498 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_100111 : Fin 3 → ℚ := ![(14789979/16777216:ℚ), (-2243501/4194304:ℚ), (-923735/4194304:ℚ)]

private def mixed_100111 : ℚ := (817639/1048576:ℚ)

private def form_100111 : CornerBilinear := cornerBilinearOf 0 shift_100111 mixed_100111

private theorem check_100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111) (cross:=mixed_100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111) (ps:=profiles) box_100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt112 pt111 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw498,pw97,pw224,pw28] (by decide +kernel) (gx:=gap5Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def pw499 := cornerPower qLo qHi (1056301/16777216:ℚ) (124901452579,124901452586) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (32498131/16777216:ℚ) (28516993567085,28516993567289) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw499,pw499,pw500,pw499]⟩

private def pw501 := cornerPower qLo qHi (21756099/33554432:ℚ) (5032217513026,5032217513052) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (11798333/33554432:ℚ) (1907827803204,1907827803228) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (45352765/33554432:ℚ) (16121241718285,16121241718340) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw501,pw502,pw503,pw502]⟩

private def gap48Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap48 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw504 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(14086685/16777216:ℚ), (8674605/16777216:ℚ), (-71511/524288:ℚ)]

private def mixed_101 : ℚ := (-5770443/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt114 pt113 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw39,pw504,pw64] (by decide +kernel) (gx:=gap48Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def box_1100000000000 : RayRectangle := box_110000000000.half true false

private def pw505 := cornerPower qLo qHi (1480679/33554432:ℚ) (71107890924,71107890929) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (432103/33554432:ℚ) (10096320831,10096320835) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (32073753/33554432:ℚ) (9309675828376,9309675828383) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (33122329/33554432:ℚ) (9796663851094,9796663851099) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw95,pw19,![pw505,pw506,pw507,pw508]⟩

private def pw509 := cornerPower qLo qHi (1804059/33554432:ℚ) (97250410828,97250410834) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (231195/33554432:ℚ) (3746910417,3746910420) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (32274661/33554432:ℚ) (9402272472998,9402272473004) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (32798949/33554432:ℚ) (9645500720639,9645500720645) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw95,pw145,![pw509,pw510,pw511,pw512]⟩

private def gap49Cap : ℚ := 4*(pw145.cert.values.hi)

private theorem gap49 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_uniform pw145 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000 : Fin 3 → ℚ := ![(7911377/8388608:ℚ), (-1929/524288:ℚ), (64645/262144:ℚ)]

private def mixed_1100000000000 : ℚ := (-125881/8192:ℚ)

private def form_1100000000000 : CornerBilinear := cornerBilinearOf 0 shift_1100000000000 mixed_1100000000000

private theorem check_1100000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000) (cross:=mixed_1100000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000) (ps:=profiles) box_1100000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt68 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw18] (by decide +kernel) (gx:=gap49Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def pw513 := cornerPower qLo qHi (543671/8388608:ℚ) (130768727166,130768727173) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (19383/8388608:ℚ) (663151328,663151331) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (8107081/8388608:ℚ) (9473322360471,9473322360478) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw95,pw95,![pw513,pw514,pw515,pw515]⟩

private def shift_1100000000001 : Fin 3 → ℚ := ![(7959527/8388608:ℚ), (-6373/65536:ℚ), (-31655/262144:ℚ)]

private def mixed_1100000000001 : ℚ := (-38413/4096:ℚ)

private def form_1100000000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000000001 mixed_1100000000001

private theorem check_1100000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001) (cross:=mixed_1100000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001) (ps:=profiles) box_1100000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt88 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw129,pw18,pw18] (by decide +kernel) (gx:=gap49Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_110000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw516 := cornerPower qLo qHi (3063979/33554432:ℚ) (225158511656,225158511665) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (81749/33554432:ℚ) (721222219,721222222) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (31539029/33554432:ℚ) (9064879082660,9064879082669) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (32587605/33554432:ℚ) (9547178026154,9547178026160) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw49,pw95,![pw516,pw517,pw518,pw519]⟩

private def shift_110000000001 : Fin 3 → ℚ := ![(3995521/4194304:ℚ), (-161259/524288:ℚ), (34031/524288:ℚ)]

private def mixed_110000000001 : ℚ := (-50937/4096:ℚ)

private def form_110000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000001 mixed_110000000001

private theorem check_110000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001) (cross:=mixed_110000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001) (ps:=profiles) box_110000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt118 pt41 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw129,pw17,pw18] (by decide +kernel) (gx:=gap21Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def box_1100000000100 : RayRectangle := box_110000000010.half false false

private def box_11000000001000 : RayRectangle := box_1100000000100.half false false

private def box_110000000010000 : RayRectangle := box_11000000001000.half true false

private def pw520 := cornerPower qLo qHi (800387/16777216:ℚ) (80463525770,80463525775) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (145027/16777216:ℚ) (5367756227,5367756230) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (16501117/16777216:ℚ) (9740424510265,9740424510270) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (16107901/16777216:ℚ) (9375109878941,9375109878948) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw240,pw95,![pw520,pw521,pw522,pw523]⟩

private def pw524 := cornerPower qLo qHi (1955273/33554432:ℚ) (110483252368,110483252374) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (120265/33554432:ℚ) (1329838341,1329838344) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (33172023/33554432:ℚ) (9819970014148,9819970014152) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (31861303/33554432:ℚ) (9212128014607,9212128014615) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw240,pw396,![pw524,pw525,pw526,pw527]⟩

private def shift_110000000010000 : Fin 3 → ℚ := ![(4007539/4194304:ℚ), (-3411/32768:ℚ), (-43603/131072:ℚ)]

private def mixed_110000000010000 : ℚ := (-5149/2048:ℚ)

private def form_110000000010000 : CornerBilinear := cornerBilinearOf 0 shift_110000000010000 mixed_110000000010000

private theorem check_110000000010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010000) (cross:=mixed_110000000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010000) (ps:=profiles) box_110000000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt102 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw129,pw18,pw17] (by decide +kernel) (gx:=gap22Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_110000000010001 : RayRectangle := box_11000000001000.half true true

private def pw528 := cornerPower qLo qHi (296433/4194304:ℚ) (150013651849,150013651856) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (1521/4194304:ℚ) (35227989,35227992) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (4160015/4194304:ℚ) (9870737350840,9870737350844) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (3930639/4194304:ℚ) (9022132802332,9022132802341) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw240,pw49,![pw528,pw529,pw530,pw531]⟩

private def shift_110000000010001 : Fin 3 → ℚ := ![(16558393/16777216:ℚ), (-356805/131072:ℚ), (-263285/262144:ℚ)]

private def mixed_110000000010001 : ℚ := (54619/1024:ℚ)

private def form_110000000010001 : CornerBilinear := cornerBilinearOf 0 shift_110000000010001 mixed_110000000010001

private theorem check_110000000010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010001) (cross:=mixed_110000000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010001) (ps:=profiles) box_110000000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt103 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw129,pw18,pw17] (by decide +kernel) (gx:=gap22Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_11000000001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001000 :=
  adaptiveCornerCheck_split box_11000000001000 true check_110000000010000 check_110000000010001

private def box_11000000001001 : RayRectangle := box_1100000000100.half false true

private def pw532 := cornerPower qLo qHi (1765637/33554432:ℚ) (93988156257,93988156263) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (192773/33554432:ℚ) (2809109594,2809109597) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (32837371/33554432:ℚ) (9663415545209,9663415545214) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (32313083/33554432:ℚ) (9420019322579,9420019322586) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw145,pw95,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (2615167/33554432:ℚ) (175171953334,175171953342) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (6273/33554432:ℚ) (12326067,12326070) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (33036417/33554432:ℚ) (9756419915272,9756419915276) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (31463553/33554432:ℚ) (9030520330837,9030520330847) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw145,pw49,![pw536,pw537,pw538,pw539]⟩

private def shift_11000000001001 : Fin 3 → ℚ := ![(16033155/16777216:ℚ), (45049/131072:ℚ), (-83781/262144:ℚ)]

private def mixed_11000000001001 : ℚ := (-9855/512:ℚ)

private def form_11000000001001 : CornerBilinear := cornerBilinearOf 0 shift_11000000001001 mixed_11000000001001

private theorem check_11000000001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000001001) (cross:=mixed_11000000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000001001) (ps:=profiles) box_11000000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt122 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw129,pw18,pw17] (by decide +kernel) (gx:=gap23Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_1100000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_split box_1100000000100 false check_11000000001000 check_11000000001001

private def box_1100000000101 : RayRectangle := box_110000000010.half false true

private def pw540 := cornerPower qLo qHi (1521491/16777216:ℚ) (222717855205,222717855213) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (51373/16777216:ℚ) (1036163041,1036163044) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (16304301/16777216:ℚ) (9556929733205,9556929733210) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (15780013/16777216:ℚ) (9074446054282,9074446054291) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw95,pw49,![pw540,pw541,pw542,pw543]⟩

private def shift_1100000000101 : Fin 3 → ℚ := ![(4062847/4194304:ℚ), (-128135/262144:ℚ), (-153237/262144:ℚ)]

private def mixed_1100000000101 : ℚ := (-1173/512:ℚ)

private def form_1100000000101 : CornerBilinear := cornerBilinearOf 0 shift_1100000000101 mixed_1100000000101

private theorem check_1100000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101) (cross:=mixed_1100000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101) (ps:=profiles) box_1100000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt124 pt118 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw129,pw18,pw17] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_110000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 false check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw544 := cornerPower qLo qHi (3774025/33554432:ℚ) (313297963079,313297963089) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (420279/33554432:ℚ) (9661954597,9661954601) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (31877559/33554432:ℚ) (9219578660326,9219578660334) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw49,pw49,![pw544,pw545,pw546,pw546]⟩

private def shift_110000000011 : Fin 3 → ℚ := ![(16518377/16777216:ℚ), (-523259/524288:ℚ), (-251131/262144:ℚ)]

private def mixed_110000000011 : ℚ := (39563/4096:ℚ)

private def form_110000000011 : CornerBilinear := cornerBilinearOf 0 shift_110000000011 mixed_110000000011

private theorem check_110000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011) (cross:=mixed_110000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011) (ps:=profiles) box_110000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt125 pt119 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw129,pw18,pw18] (by decide +kernel) (gx:=gap21Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw547 := cornerPower qLo qHi (5125809/33554432:ℚ) (508967973324,508967973337) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (1165647/33554432:ℚ) (48668718932,48668718937) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (30525775/33554432:ℚ) (8607651592992,8607651593003) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (32622927/33554432:ℚ) (9563584849199,9563584849205) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw37,pw49,![pw547,pw548,pw549,pw550]⟩

private def shift_1100000001 : Fin 3 → ℚ := ![(2029859/2097152:ℚ), (-289653/524288:ℚ), (-835321/1048576:ℚ)]

private def mixed_1100000001 : ℚ := (138049/32768:ℚ)

private def form_1100000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000001 mixed_1100000001

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001) (cross:=mixed_1100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001) (ps:=profiles) box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt126 pt42 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw96,pw17,pw27] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half false false

private def pw551 := cornerPower qLo qHi (2223961/16777216:ℚ) (406488659485,406488659497) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (135335/16777216:ℚ) (4810414657,4810414661) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (16650407/16777216:ℚ) (9880467222665,9880467222669) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (14815399/16777216:ℚ) (8211105899427,8211105899441) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw145,pw37,![pw551,pw552,pw553,pw554]⟩

private def shift_110000001000 : Fin 3 → ℚ := ![(16206663/16777216:ℚ), (50285/262144:ℚ), (-350705/524288:ℚ)]

private def mixed_110000001000 : ℚ := (-82769/16384:ℚ)

private def form_110000001000 : CornerBilinear := cornerBilinearOf 0 shift_110000001000 mixed_110000001000

private theorem check_110000001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000) (cross:=mixed_110000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000) (ps:=profiles) box_110000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt109 pt124 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw129,pw27,pw17] (by decide +kernel) (gx:=gap19Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_110000001001 : RayRectangle := box_11000000100.half false true

private def pw555 := cornerPower qLo qHi (4491259/33554432:ℚ) (412783769138,412783769150) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (751621/33554432:ℚ) (24277644721,24277644725) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (33257477/33554432:ℚ) (9860095155400,9860095155404) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (30111749/33554432:ℚ) (8423347463258,8423347463270) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw95,pw37,![pw555,pw556,pw557,pw558]⟩

private def shift_110000001001 : Fin 3 → ℚ := ![(16807097/16777216:ℚ), (-550149/262144:ℚ), (-1168657/1048576:ℚ)]

private def mixed_110000001001 : ℚ := (192239/8192:ℚ)

private def form_110000001001 : CornerBilinear := cornerBilinearOf 0 shift_110000001001 mixed_110000001001

private theorem check_110000001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001001) (cross:=mixed_110000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001001) (ps:=profiles) box_110000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt128 pt125 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw129,pw18,pw17] (by decide +kernel) (gx:=gap20Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 false check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw559 := cornerPower qLo qHi (2558341/16777216:ℚ) (507532322625,507532322638) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (587387/16777216:ℚ) (49274090870,49274090875) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (16316027/16777216:ℚ) (9567825967315,9567825967321) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (15267451/16777216:ℚ) (8611731055997,8611731056008) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw49,pw37,![pw559,pw560,pw561,pw562]⟩

private def shift_11000000101 : Fin 3 → ℚ := ![(8009587/8388608:ℚ), (-312375/524288:ℚ), (-505321/1048576:ℚ)]

private def mixed_11000000101 : ℚ := (26405/8192:ℚ)

private def form_11000000101 : CornerBilinear := cornerBilinearOf 0 shift_11000000101 mixed_11000000101

private theorem check_11000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000101) (cross:=mixed_11000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000101) (ps:=profiles) box_11000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt129 pt126 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw97,pw96,pw18,pw17] (by decide +kernel) (gx:=gap21Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw563 := cornerPower qLo qHi (3144915/16777216:ℚ) (703973573579,703973573594) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (1049389/16777216:ℚ) (123608538154,123608538161) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (15729453/16777216:ℚ) (9028406462597,9028406462606) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw563,pw564,pw565,pw565]⟩

private def shift_1100000011 : Fin 3 → ℚ := ![(3969067/4194304:ℚ), (-120461/262144:ℚ), (-472717/1048576:ℚ)]

private def mixed_1100000011 : ℚ := (44659/16384:ℚ)

private def form_1100000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000011 mixed_1100000011

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011) (cross:=mixed_1100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011) (ps:=profiles) box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt130 pt127 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw115,pw18,pw18] (by decide +kernel) (gx:=gap15Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw566 := cornerPower qLo qHi (4287671/16777216:ℚ) (1150567725619,1150567725638) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (2003785/16777216:ℚ) (344578042096,344578042107) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (14586697/16777216:ℚ) (8011116139040,8011116139055) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (16683849/16777216:ℚ) (9911938823870,9911938823874) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw566,pw567,pw568,pw569]⟩

private def shift_11000001 : Fin 3 → ℚ := ![(7723395/8388608:ℚ), (-183265/1048576:ℚ), (-144185/524288:ℚ)]

private def mixed_11000001 : ℚ := (89085/131072:ℚ)

private def form_11000001 : CornerBilinear := cornerBilinearOf 0 shift_11000001 mixed_11000001

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001) (cross:=mixed_11000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001) (ps:=profiles) box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt131 pt43 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw50,pw17,pw41] (by decide +kernel) (gx:=gap16Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half false false

private def pw570 := cornerPower qLo qHi (7629791/33554432:ℚ) (956077460350,956077460368) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (1807393/33554432:ℚ) (97535420709,97535420715) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (34313249/33554432:ℚ) (10360794907166,10360794907171) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (26973217/33554432:ℚ) (7074868633716,7074868633735) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw95,pw13,![pw570,pw571,pw572,pw573]⟩

private def shift_1100001000 : Fin 3 → ℚ := ![(7870721/8388608:ℚ), (207335/524288:ℚ), (-937599/2097152:ℚ)]

private def mixed_1100001000 : ℚ := (-103781/65536:ℚ)

private def form_1100001000 : CornerBilinear := cornerBilinearOf 0 shift_1100001000 mixed_1100001000

private theorem check_1100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000) (cross:=mixed_1100001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000) (ps:=profiles) box_1100001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt111 pt129 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw96,pw40,pw116] (by decide +kernel) (gx:=gap49Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_1100001001 : RayRectangle := box_110000100.half false true

private def pw574 := cornerPower qLo qHi (1998973/8388608:ℚ) (1029802274908,1029802274927) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (622467/8388608:ℚ) (162057170902,162057170910) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (8486787/8388608:ℚ) (10186135592317,10186135592321) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (6913923/8388608:ℚ) (7360681910849,7360681910867) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw49,pw13,![pw574,pw575,pw576,pw577]⟩

private def shift_1100001001 : Fin 3 → ℚ := ![(8154617/8388608:ℚ), (-360457/524288:ℚ), (-650351/1048576:ℚ)]

private def mixed_1100001001 : ℚ := (129661/32768:ℚ)

private def form_1100001001 : CornerBilinear := cornerBilinearOf 0 shift_1100001001 mixed_1100001001

private theorem check_1100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001001) (cross:=mixed_1100001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001001) (ps:=profiles) box_1100001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt133 pt130 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw115,pw27,pw52] (by decide +kernel) (gx:=gap21Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_split box_110000100 false check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def box_1100001010 : RayRectangle := box_110000101.half true false

private def pw578 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (411757/2097152:ℚ) (757615893249,757615893265) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (112531/2097152:ℚ) (96946165084,96946165090) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (2078611/2097152:ℚ) (9860235657601,9860235657605) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (1816467/2097152:ℚ) (7963326850882,7963326850897) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw49,pw578,![pw579,pw580,pw581,pw582]⟩

private def pw583 := cornerPower qLo qHi (1871939/8388608:ℚ) (928021990905,928021990923) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (749501/8388608:ℚ) (217522810084,217522810093) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (8089533/8388608:ℚ) (9440842862590,9440842862597) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (7565245/8388608:ℚ) (8489608069150,8489608069163) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw37,pw578,![pw583,pw584,pw585,pw586]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw50.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001010 : Fin 3 → ℚ := ![(8161775/8388608:ℚ), (-167895/262144:ℚ), (-348179/524288:ℚ)]

private def mixed_1100001010 : ℚ := (8547/2048:ℚ)

private def form_1100001010 : CornerBilinear := cornerBilinearOf 0 shift_1100001010 mixed_1100001010

private theorem check_1100001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001010) (cross:=mixed_1100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001010) (ps:=profiles) box_1100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt135 pt131 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw115,pw18,pw17] (by decide +kernel) (gx:=gap15Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_1100001011 : RayRectangle := box_110000101.half true true

private def pw587 := cornerPower qLo qHi (272669/1048576:ℚ) (1182643260779,1182643260799) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (120547/1048576:ℚ) (324352515633,324352515643) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (1038051/1048576:ℚ) (9841378321157,9841378321161) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (906979/1048576:ℚ) (7945900311098,7945900311114) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw587,pw588,pw589,pw590]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw85.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001011 : Fin 3 → ℚ := ![(1977809/2097152:ℚ), (-90363/262144:ℚ), (-132333/262144:ℚ)]

private def mixed_1100001011 : ℚ := (10633/4096:ℚ)

private def form_1100001011 : CornerBilinear := cornerBilinearOf 0 shift_1100001011 mixed_1100001011

private theorem check_1100001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001011) (cross:=mixed_1100001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001011) (ps:=profiles) box_1100001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt134 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw50,pw27,pw116] (by decide +kernel) (gx:=gap15Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_split box_110000101 true check_1100001010 check_1100001011

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw591 := cornerPower qLo qHi (10729935/33554432:ℚ) (1641350678702,1641350678725) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (6047281/33554432:ℚ) (661434989909,661434989924) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (31213105/33554432:ℚ) (8916854958938,8916854958948) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw591,pw592,pw593,pw593]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(15489461/16777216:ℚ), (-469345/2097152:ℚ), (-619411/2097152:ℚ)]

private def mixed_11000011 : ℚ := (280985/262144:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 0 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt137 pt132 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw85,pw18,pw18] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw594 := cornerPower qLo qHi (3168249/8388608:ℚ) (2136810288796,2136810288821) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (2074631/8388608:ℚ) (1092258740209,1092258740228) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (6268935/8388608:ℚ) (6302434952707,6302434952730) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (9414663/8388608:ℚ) (12006880919306,12006880919324) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw594,pw595,pw596,pw597]⟩

private def pw598 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_1100010 : Fin 3 → ℚ := ![(7383649/8388608:ℚ), (-837/65536:ℚ), (-185309/1048576:ℚ)]

private def mixed_1100010 : ℚ := (75109/262144:ℚ)

private def form_1100010 : CornerBilinear := cornerBilinearOf 0 shift_1100010 mixed_1100010

private theorem check_1100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100010) (cross:=mixed_1100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100010) (ps:=profiles) box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt132 pt44 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw38,pw62,pw598] (by decide +kernel) (gx:=gap17Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw599 := cornerPower qLo qHi (14811213/33554432:ℚ) (2735809698065,2735809698092) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (10354611/33554432:ℚ) (1551288680768,1551288680790) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (27131827/33554432:ℚ) (7140919858353,7140919858373) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (35520435/33554432:ℚ) (10944440424121,10944440424130) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw599,pw600,pw601,pw602]⟩

private def shift_1100011 : Fin 3 → ℚ := ![(14470497/16777216:ℚ), (40137/2097152:ℚ), (-73817/2097152:ℚ)]

private def mixed_1100011 : ℚ := (2047/65536:ℚ)

private def form_1100011 : CornerBilinear := cornerBilinearOf 0 shift_1100011 mixed_1100011

private theorem check_1100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100011) (cross:=mixed_1100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100011) (ps:=profiles) box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt138 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw72,pw52,pw80] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def pw603 := cornerPower qLo qHi (13319659/33554432:ℚ) (2312187465090,2312187465116) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (5554709/33554432:ℚ) (578101227715,578101227729) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (37011989/33554432:ℚ) (11681740844547,11681740844562) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (22331925/33554432:ℚ) (5244945951303,5244945951328) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw49,pw3,![pw603,pw604,pw605,pw606]⟩

private def shift_11001000 : Fin 3 → ℚ := ![(14789979/16777216:ℚ), (45461/131072:ℚ), (-923735/4194304:ℚ)]

private def mixed_11001000 : ℚ := (-6429/8192:ℚ)

private def form_11001000 : CornerBilinear := cornerBilinearOf 0 shift_11001000 mixed_11001000

private theorem check_11001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000) (cross:=mixed_11001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000) (ps:=profiles) box_11001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt113 pt134 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw85,pw53,pw98] (by decide +kernel) (gx:=gap14Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw607 := cornerPower qLo qHi (3597717/8388608:ℚ) (2613774324422,2613774324449) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (1645163/8388608:ℚ) (756256634797,756256634813) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (8985195/8388608:ℚ) (11150426707621,11150426707632) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (5839467/8388608:ℚ) (5631951974743,5631951974768) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw37,pw3,![pw607,pw608,pw609,pw610]⟩

private def shift_11001001 : Fin 3 → ℚ := ![(7246457/8388608:ℚ), (660753/1048576:ℚ), (-393885/2097152:ℚ)]

private def mixed_11001001 : ℚ := (-341693/262144:ℚ)

private def form_11001001 : CornerBilinear := cornerBilinearOf 0 shift_11001001 mixed_11001001

private theorem check_11001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001001) (cross:=mixed_11001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001001) (ps:=profiles) box_11001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt141 pt137 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw223,pw78,pw80,pw62] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def box_110010100 : RayRectangle := box_11001010.half false false

private def pw611 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (11742219/33554432:ℚ) (1893466171331,1893466171355) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (5034997/33554432:ℚ) (494750303652,494750303665) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (34395125/33554432:ℚ) (10400006070936,10400006070941) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (26006517/33554432:ℚ) (6677222466422,6677222466444) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw37,pw611,![pw612,pw613,pw614,pw615]⟩

private def pw616 := cornerPower qLo qHi (9707173/33554432:ℚ) (1400388903900,1400388903921) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (4972891/33554432:ℚ) (485112744332,485112744345) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (32235867/33554432:ℚ) (9384366333522,9384366333529) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (30138715/33554432:ℚ) (8435306549005,8435306549017) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw578,pw13,![pw616,pw617,pw618,pw619]⟩

private def pw620 := cornerPower qLo qHi (12397315/33554432:ℚ) (2063606754602,2063606754627) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (6477053/33554432:ℚ) (737473585832,737473585848) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (33740029/33554432:ℚ) (10087809507393,10087809507397) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (27448573/33554432:ℚ) (7273501458492,7273501458511) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw578,pw611,![pw620,pw621,pw622,pw623]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw38.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010100 : Fin 3 → ℚ := ![(4338909/4194304:ℚ), (-586527/1048576:ℚ), (-1572997/2097152:ℚ)]

private def mixed_110010100 : ℚ := (326669/131072:ℚ)

private def form_110010100 : CornerBilinear := cornerBilinearOf 0 shift_110010100 mixed_110010100

private theorem check_110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010100) (cross:=mixed_110010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010100) (ps:=profiles) box_110010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt143 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw498,pw78,pw27,pw116] (by decide +kernel) (gx:=gap50Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_110010101 : RayRectangle := box_11001010.half false true

private def pw624 := cornerPower qLo qHi (12992079/33554432:ℚ) (2222708645255,2222708645281) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (7979441/33554432:ℚ) (1026446160734,1026446160753) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (33145265/33554432:ℚ) (9807418146278,9807418146282) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (28950961/33554432:ℚ) (7914521353109,7914521353125) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw13,pw611,![pw624,pw625,pw626,pw627]⟩

private def shift_110010101 : Fin 3 → ℚ := ![(18086601/16777216:ℚ), (-415091/524288:ℚ), (-234623/262144:ℚ)]

private def mixed_110010101 : ℚ := (213999/65536:ℚ)

private def form_110010101 : CornerBilinear := cornerBilinearOf 0 shift_110010101 mixed_110010101

private theorem check_110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010101) (cross:=mixed_110010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010101) (ps:=profiles) box_110010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt145 pt138 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw38,pw27,pw52] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private theorem check_11001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_split box_11001010 false check_110010100 check_110010101

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw628 := cornerPower qLo qHi (3986209/8388608:ℚ) (3075043960563,3075043960590) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (2305247/8388608:ℚ) (1290861734293,1290861734314) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (8596703/8388608:ℚ) (10396022406300,10396022406306) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (6499551/8388608:ℚ) (6673839872849,6673839872870) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw628,pw629,pw630,pw631]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw498.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw498 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11001011 : Fin 3 → ℚ := ![(832405/1048576:ℚ), (13747/16384:ℚ), (-247389/2097152:ℚ)]

private def mixed_11001011 : ℚ := (-76027/65536:ℚ)

private def form_11001011 : CornerBilinear := cornerBilinearOf 0 shift_11001011 mixed_11001011

private theorem check_11001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001011) (cross:=mixed_11001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001011) (ps:=profiles) box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt142 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw61,pw41,pw62] (by decide +kernel) (gx:=gap16Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw632 := cornerPower qLo qHi (8463861/16777216:ℚ) (3380852439304,3380852439331) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (6216203/16777216:ℚ) (2072872349194,2072872349218) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (14604811/16777216:ℚ) (8026889603972,8026889603987) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (16701963/16777216:ℚ) (9929000967212,9929000967216) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw3,pw611,![pw632,pw633,pw634,pw635]⟩

private def pw636 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_1100110 : Fin 3 → ℚ := ![(14944117/16777216:ℚ), (-44561/1048576:ℚ), (-310627/2097152:ℚ)]

private def mixed_1100110 : ℚ := (145635/524288:ℚ)

private def form_1100110 : CornerBilinear := cornerBilinearOf 0 shift_1100110 mixed_1100110

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110) (cross:=mixed_1100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110) (ps:=profiles) box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt146 pt140 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw636,pw498,pw18,pw40] (by decide +kernel) (gx:=gap17Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def box_110011100 : RayRectangle := box_11001110.half false false

private def pw637 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (13941377/33554432:ℚ) (2485565515727,2485565515754) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (9127295/33554432:ℚ) (1270134851180,1270134851201) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (32195967/33554432:ℚ) (9365962842807,9365962842814) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (30098815/33554432:ℚ) (8417613617384,8417613617396) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw637,pw611,![pw638,pw639,pw640,pw641]⟩

private def pw642 := cornerPower qLo qHi (16531733/33554432:ℚ) (3256361313115,3256361313143) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (10731243/33554432:ℚ) (1641667815405,1641667815428) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (33799915/33554432:ℚ) (10116203146698,10116203146702) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (27508459/33554432:ℚ) (7298669244775,7298669244793) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw637,pw3,![pw642,pw643,pw644,pw645]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw38.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011100 : Fin 3 → ℚ := ![(5197353/4194304:ℚ), (-987925/1048576:ℚ), (-2305209/2097152:ℚ)]

private def mixed_110011100 : ℚ := (362401/131072:ℚ)

private def form_110011100 : CornerBilinear := cornerBilinearOf 0 shift_110011100 mixed_110011100

private theorem check_110011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011100) (cross:=mixed_110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011100) (ps:=profiles) box_110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt147 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw51,pw27,pw116] (by decide +kernel) (gx:=gap54Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_110011101 : RayRectangle := box_11001110.half false true

private def pw646 := cornerPower qLo qHi (3727225/8388608:ℚ) (2764463828274,2764463828301) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (2564231/8388608:ℚ) (1528156689749,1528156689772) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (7807111/8388608:ℚ) (8923801253279,8923801253289) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw611,pw611,![pw646,pw647,pw648,pw648]⟩

private def pw649 := cornerPower qLo qHi (8629647/16777216:ℚ) (3486412308930,3486412308957) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (6050417/16777216:ℚ) (1985936177111,1985936177136) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (16536177/16777216:ℚ) (9773246519836,9773246519841) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (14439025/16777216:ℚ) (7882952879102,7882952879118) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw611,pw3,![pw649,pw650,pw651,pw652]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw72.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011101 : Fin 3 → ℚ := ![(1190247/1048576:ℚ), (-638833/1048576:ℚ), (-846507/1048576:ℚ)]

private def mixed_110011101 : ℚ := (119981/65536:ℚ)

private def form_110011101 : CornerBilinear := cornerBilinearOf 0 shift_110011101 mixed_110011101

private theorem check_110011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011101) (cross:=mixed_110011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011101) (ps:=profiles) box_110011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt150 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw636,pw498,pw27,pw52] (by decide +kernel) (gx:=gap55Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_11001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_split box_11001110 false check_110011100 check_110011101

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw653 := cornerPower qLo qHi (9484733/16777216:ℚ) (4049608620730,4049608620758) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (7292483/16777216:ℚ) (2669869801143,2669869801170) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (15681091/16777216:ℚ) (8984449281072,8984449281081) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw653,pw654,pw655,pw655]⟩

private def shift_11001111 : Fin 3 → ℚ := ![(8876907/8388608:ℚ), (-211905/524288:ℚ), (-147399/262144:ℚ)]

private def mixed_11001111 : ℚ := (154325/131072:ℚ)

private def form_11001111 : CornerBilinear := cornerBilinearOf 0 shift_11001111 mixed_11001111

private theorem check_11001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001111) (cross:=mixed_11001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001111) (ps:=profiles) box_11001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt152 pt148 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw223,pw18,pw18] (by decide +kernel) (gx:=gap53Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_1100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_split box_1100111 false check_11001110 check_11001111

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw656 := cornerPower qLo qHi (22329637/33554432:ℚ) (5244094270508,5244094270534) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (19613403/33554432:ℚ) (4269643311953,4269643311981) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (44779227/33554432:ℚ) (15799310016479,15799310016531) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw656,pw657,pw657,pw658]⟩

private def shift_11010 : Fin 3 → ℚ := ![(869163/1048576:ℚ), (376777/4194304:ℚ), (-227877/4194304:ℚ)]

private def mixed_11010 : ℚ := (58315/1048576:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt140 pt45 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw86,pw28,pw493] (by decide +kernel) (gx:=gap18Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw659 := cornerPower qLo qHi (13241431/16777216:ℚ) (6872103161670,6872103161690) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (11924393/16777216:ℚ) (5820710916384,5820710916408) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (20313001/16777216:ℚ) (13540596073967,13540596073997) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw659,pw660,pw660,pw661]⟩

private def shift_11011 : Fin 3 → ℚ := ![(3411927/4194304:ℚ), (216289/2097152:ℚ), (31023/4194304:ℚ)]

private def mixed_11011 : ℚ := (1257/524288:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 0 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw73,pw52,pw16] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw662 := cornerPower qLo qHi (743055/1048576:ℚ) (5793259327629,5793259327654) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (436593/1048576:ℚ) (2493934737843,2493934737869) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (1354097/1048576:ℚ) (14997189115275,14997189115319) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw37,pw0,![pw662,pw663,pw664,pw663]⟩

private def pw665 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_111000 : Fin 3 → ℚ := ![(14086685/16777216:ℚ), (-216293/2097152:ℚ), (-71511/524288:ℚ)]

private def mixed_111000 : ℚ := (36473/262144:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 0 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt115 pt142 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw223,pw665,pw73] (by decide +kernel) (gx:=gap13Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw666 := cornerPower qLo qHi (25758281/33554432:ℚ) (6576487174231,6576487174252) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (16184759/33554432:ℚ) (3148702878755,3148702878782) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (41350583/33554432:ℚ) (13925359445600,13925359445634) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw666,pw667,pw668,pw667]⟩

private def shift_111001 : Fin 3 → ℚ := ![(12900655/16777216:ℚ), (969737/2097152:ℚ), (-571731/8388608:ℚ)]

private def mixed_111001 : ℚ := (-426553/1048576:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 0 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt156 pt147 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw14,pw29,pw169] (by decide +kernel) (gx:=gap16Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw669 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (2642739/4194304:ℚ) (4808920503217,4808920503244) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (1551565/4194304:ℚ) (2067619674185,2067619674210) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (4697293/4194304:ℚ) (11966323324615,11966323324633) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (2600141/4194304:ℚ) (4686643552340,4686643552367) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw13,pw669,![pw670,pw671,pw672,pw673]⟩

private def pw674 := cornerPower qLo qHi (23113763/33554432:ℚ) (5538950470932,5538950470957) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (14634973/33554432:ℚ) (2684393242990,2684393243017) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (35606493/33554432:ℚ) (10986496917820,10986496917830) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (23023581/33554432:ℚ) (5504736811464,5504736811489) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw611,pw669,![pw674,pw675,pw676,pw677]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100 : Fin 3 → ℚ := ![(2806469/4194304:ℚ), (262185/262144:ℚ), (156007/2097152:ℚ)]

private def mixed_1110100 : ℚ := (-657393/524288:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 0 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt158 pt152 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw223,pw80,pw62] (by decide +kernel) (gx:=gap52Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def box_111010100 : RayRectangle := box_11101010.half true false

private def pw678 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (9273343/16777216:ℚ) (3907492862286,3907492862314) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (6455297/16777216:ℚ) (2200653879655,2200653879681) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (16941057/16777216:ℚ) (10155223945605,10155223945609) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (13795329/16777216:ℚ) (7333266543066,7333266543084) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw611,pw678,![pw679,pw680,pw681,pw682]⟩

private def pw683 := cornerPower qLo qHi (10023655/16777216:ℚ) (4420320285028,4420320285055) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (7802137/16777216:ℚ) (2971597232589,2971597232617) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (16190745/16777216:ℚ) (9451646590705,9451646590712) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (15142169/16777216:ℚ) (8499996676307,8499996676320) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw3,pw678,![pw683,pw684,pw685,pw686]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw14.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010100 : Fin 3 → ℚ := ![(9988363/8388608:ℚ), (-322351/524288:ℚ), (-216865/262144:ℚ)]

private def mixed_111010100 : ℚ := (52387/32768:ℚ)

private def form_111010100 : CornerBilinear := cornerBilinearOf 0 shift_111010100 mixed_111010100

private theorem check_111010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100) (cross:=mixed_111010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100) (ps:=profiles) box_111010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt160 pt153 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw39,pw27,pw52] (by decide +kernel) (gx:=gap53Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_111010101 : RayRectangle := box_11101010.half true true

private def pw687 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (20142029/33554432:ℚ) (4453467960445,4453467960472) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (13412403/33554432:ℚ) (2337756683707,2337756683732) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (34383923/33554432:ℚ) (10394638103320,10394638103325) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (25995315/33554432:ℚ) (6672664475105,6672664475126) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw611,pw687,![pw688,pw689,pw690,pw691]⟩

private def pw692 := cornerPower qLo qHi (5358533/8388608:ℚ) (4914695029475,4914695029501) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (4078651/8388608:ℚ) (3188834472878,3188834472905) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (8272955/8388608:ℚ) (9782365456681,9782365456685) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (7224379/8388608:ℚ) (7891376569254,7891376569269) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw3,pw687,![pw692,pw693,pw694,pw695]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw79.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010101 : Fin 3 → ℚ := ![(5680139/4194304:ℚ), (-1280161/2097152:ℚ), (-586165/524288:ℚ)]

private def mixed_111010101 : ℚ := (208521/131072:ℚ)

private def form_111010101 : CornerBilinear := cornerBilinearOf 0 shift_111010101 mixed_111010101

private theorem check_111010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010101) (cross:=mixed_111010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010101) (ps:=profiles) box_111010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt162 pt161 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw14,pw27,pw116] (by decide +kernel) (gx:=gap53Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private theorem check_11101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_split box_11101010 true check_111010100 check_111010101

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw696 := cornerPower qLo qHi (6084439/8388608:ℚ) (6010994024022,6010994024046) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (4401321/8388608:ℚ) (3597834123805,3597834123833) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (8595625/8388608:ℚ) (10393956278851,10393956278857) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (6498473/8388608:ℚ) (6672085551655,6672085551677) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw3,pw669,![pw696,pw697,pw698,pw699]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw160.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw700 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def shift_11101011 : Fin 3 → ℚ := ![(2048977/2097152:ℚ), (464499/2097152:ℚ), (-8429/16384:ℚ)]

private def mixed_11101011 : ℚ := (34055/131072:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 0 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt159 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw700,pw636,pw40,pw62] (by decide +kernel) (gx:=gap53Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw701 := cornerPower qLo qHi (7403705/8388608:ℚ) (8204089226904,8204089226918) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (5179207/8388608:ℚ) (4656575435622,4656575435649) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (9373511/8388608:ℚ) (11923804179207,11923804179224) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw701,pw702,pw703,pw702]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw700.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw700 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111011 : Fin 3 → ℚ := ![(5349085/8388608:ℚ), (2980545/4194304:ℚ), (119315/2097152:ℚ)]

private def mixed_111011 : ℚ := (-660695/1048576:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 0 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt157 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw160,pw178,pw169] (by decide +kernel) (gx:=gap17Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw704 := cornerPower qLo qHi (22804543/33554432:ℚ) (5421963485163,5421963485189) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (19138497/33554432:ℚ) (4106950550147,4106950550174) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (27527105/33554432:ℚ) (7306511991234,7306511991252) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (35915713/33554432:ℚ) (11138103132076,11138103132087) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw669,pw3,![pw704,pw705,pw706,pw707]⟩

private def pw708 := cornerPower qLo qHi (24874317/33554432:ℚ) (6222385198581,6222385198604) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (21263027/33554432:ℚ) (4852657277670,4852657277697) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (29651635/33554432:ℚ) (8220259707368,8220259707382) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (33845939/33554432:ℚ) (10138044431482,10138044431486) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw669,pw687,![pw708,pw709,pw710,pw711]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111000 : Fin 3 → ℚ := ![(2311963/2097152:ℚ), (-1220341/4194304:ℚ), (-578649/1048576:ℚ)]

private def mixed_1111000 : ℚ := (98723/131072:ℚ)

private def form_1111000 : CornerBilinear := cornerBilinearOf 0 shift_1111000 mixed_1111000

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111000) (cross:=mixed_1111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111000) (ps:=profiles) box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt163 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw700,pw64,pw18,pw41] (by decide +kernel) (gx:=gap56Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def pw712 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (22509807/33554432:ℚ) (5311316491235,5311316491261) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (17336081/33554432:ℚ) (3511028838457,3511028838485) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (34113297/33554432:ℚ) (10265266056332,10265266056337) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (27821841/33554432:ℚ) (7430894027700,7430894027718) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw3,pw712,![pw713,pw714,pw715,pw716]⟩

private def pw717 := cornerPower qLo qHi (23005073/33554432:ℚ) (5497724841689,5497724841714) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (18937967/33554432:ℚ) (4038955847501,4038955847529) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (31520879/33554432:ℚ) (9056612305956,9056612305965) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw687,pw687,![pw717,pw718,pw719,pw719]⟩

private def pw720 := cornerPower qLo qHi (6007729/8388608:ℚ) (5891322863829,5891322863853) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (5002319/8388608:ℚ) (4407035714888,4407035714915) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (8148047/8388608:ℚ) (9549306210721,9549306210727) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (7623759/8388608:ℚ) (8593917538672,8593917538684) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw687,pw712,![pw720,pw721,pw722,pw723]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw160.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100100 : Fin 3 → ℚ := ![(7188439/8388608:ℚ), (27891/2097152:ℚ), (-226427/1048576:ℚ)]

private def mixed_111100100 : ℚ := (6229/16384:ℚ)

private def form_111100100 : CornerBilinear := cornerBilinearOf 0 shift_111100100 mixed_111100100

private theorem check_111100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100100) (cross:=mixed_111100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100100) (ps:=profiles) box_111100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt168 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw160,pw27,pw17] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_111100101 : RayRectangle := box_11110010.half true true

private def pw724 := cornerPower qLo qHi (25341087/33554432:ℚ) (6408464740387,6408464740409) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (20796257/33554432:ℚ) (4684904220642,4684904220669) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (33379169/33554432:ℚ) (9917340099015,9917340099019) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (29184865/33554432:ℚ) (8016109308226,8016109308241) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw687,pw669,![pw724,pw725,pw726,pw727]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw15.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw15 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100101 : Fin 3 → ℚ := ![(10810379/4194304:ℚ), (-5119515/2097152:ℚ), (-2850485/1048576:ℚ)]

private def mixed_111100101 : ℚ := (258889/65536:ℚ)

private def form_111100101 : CornerBilinear := cornerBilinearOf 0 shift_111100101 mixed_111100101

private theorem check_111100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100101) (cross:=mixed_111100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100101) (ps:=profiles) box_111100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt168 pt164 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw160,pw27,pw52] (by decide +kernel) (gx:=gap61Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_11110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110010 :=
  adaptiveCornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw728 := cornerPower qLo qHi (6733829/8388608:ℚ) (7059118772238,7059118772258) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (5849083/8388608:ℚ) (5646658438417,5646658438442) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (7946235/8388608:ℚ) (9177158165604,9177158165612) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw669,pw669,![pw728,pw729,pw730,pw730]⟩

private def shift_11110011 : Fin 3 → ℚ := ![(1354613/1048576:ℚ), (-1147167/2097152:ℚ), (-1613937/2097152:ℚ)]

private def mixed_11110011 : ℚ := (275015/262144:ℚ)

private def form_11110011 : CornerBilinear := cornerBilinearOf 0 shift_11110011 mixed_11110011

private theorem check_11110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110011) (cross:=mixed_11110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110011) (ps:=profiles) box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt169 pt171 pt167 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw73,pw18,pw27] (by decide +kernel) (gx:=gap59Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw731 := cornerPower qLo qHi (15302889/16777216:ℚ) (8643434523386,8643434523398) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (14057239/16777216:ℚ) (7555155217676,7555155217693) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (18251543/16777216:ℚ) (11428189599950,11428189599964) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw0,pw669,![pw731,pw732,pw732,pw733]⟩

private def shift_111101 : Fin 3 → ℚ := ![(6658159/8388608:ℚ), (500271/4194304:ℚ), (4995/524288:ℚ)]

private def mixed_111101 : ℚ := (7857/1048576:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 0 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt166 pt172 pt155 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw98,pw17,pw63] (by decide +kernel) (gx:=gap60Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw734 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (27333081/33554432:ℚ) (7225055276918,7225055276937) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (18804263/33554432:ℚ) (3993853355381,3993853355408) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (35581479/33554432:ℚ) (10974266454162,10974266454172) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (22998567/33554432:ℚ) (5495260752016,5495260752041) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw3,pw734,![pw735,pw736,pw737,pw738]⟩

private def pw739 := cornerPower qLo qHi (14266455/16777216:ℚ) (7734149761365,7734149761381) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (10899369/16777216:ℚ) (5047858105120,5047858105147) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (17190825/16777216:ℚ) (10393549012799,10393549012804) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (12996521/16777216:ℚ) (6671739752395,6671739752416) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw687,pw734,![pw739,pw740,pw741,pw742]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw700.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw700 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111000 : Fin 3 → ℚ := ![(4854391/8388608:ℚ), (2272809/2097152:ℚ), (-112181/2097152:ℚ)]

private def mixed_11111000 : ℚ := (-98249/131072:ℚ)

private def form_11111000 : CornerBilinear := cornerBilinearOf 0 shift_11111000 mixed_11111000

private theorem check_11111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111000) (cross:=mixed_11111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111000) (ps:=profiles) box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt174 pt171 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw64,pw40,pw62] (by decide +kernel) (gx:=gap61Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def box_111110010 : RayRectangle := box_11111001.half true false

private def pw743 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (26642797/33554432:ℚ) (6937998252322,6937998252342) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (21591699/33554432:ℚ) (4972081135582,4972081135608) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (34174611/33554432:ℚ) (10294524643115,10294524643120) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (27883155/33554432:ℚ) (7456866518643,7456866518661) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw687,pw743,![pw744,pw745,pw746,pw747]⟩

private def pw748 := cornerPower qLo qHi (13985563/16777216:ℚ) (7494189246063,7494189246081) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (12228837/16777216:ℚ) (6058004443757,6058004443781) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (16423141/16777216:ℚ) (9667572182966,9667572182971) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (15374565/16777216:ℚ) (8707688473560,8707688473571) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw669,pw743,![pw748,pw749,pw750,pw751]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw700.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw700 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110010 : Fin 3 → ℚ := ![(15490897/8388608:ℚ), (-2687877/2097152:ℚ), (-791317/524288:ℚ)]

private def mixed_111110010 : ℚ := (66475/32768:ℚ)

private def form_111110010 : CornerBilinear := cornerBilinearOf 0 shift_111110010 mixed_111110010

private theorem check_111110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110010) (cross:=mixed_111110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110010) (ps:=profiles) box_111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt176 pt172 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw700,pw27,pw17] (by decide +kernel) (gx:=gap59Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_111110011 : RayRectangle := box_11111001.half true true

private def pw752 := cornerPower qLo qHi (29201169/33554432:ℚ) (8023208191736,8023208191751) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (25324783/33554432:ℚ) (6401931025515,6401931025537) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (33713391/33554432:ℚ) (10075189148101,10075189148105) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (29519087/33554432:ℚ) (8162094869065,8162094869079) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw669,pw734,![pw752,pw753,pw754,pw755]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw28.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110011 : Fin 3 → ℚ := ![(64252083/16777216:ℚ), (-7812087/2097152:ℚ), (-4141887/1048576:ℚ)]

private def mixed_111110011 : ℚ := (330035/65536:ℚ)

private def form_111110011 : CornerBilinear := cornerBilinearOf 0 shift_111110011 mixed_111110011

private theorem check_111110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110011) (cross:=mixed_111110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110011) (ps:=profiles) box_111110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt176 pt175 pt177 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw169,pw27,pw52] (by decide +kernel) (gx:=gap59Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private theorem check_11111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111001 :=
  adaptiveCornerCheck_split box_11111001 true check_111110010 check_111110011

private theorem check_1111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw756 := cornerPower qLo qHi (32674895/33554432:ℚ) (9587742518981,9587742518987) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (26045361/33554432:ℚ) (6693036630310,6693036630331) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (34433969/33554432:ℚ) (10418627930388,10418627930394) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw669,pw0,![pw756,pw757,pw758,pw757]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw62.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111101 : Fin 3 → ℚ := ![(-3767667/8388608:ℚ), (10670125/4194304:ℚ), (2199387/2097152:ℚ)]

private def mixed_1111101 : ℚ := (-1191987/524288:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 0 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt174 pt165 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw169,pw80,pw116] (by decide +kernel) (gx:=gap56Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def pw759 := cornerPower qLo qHi (14390017/16777216:ℚ) (7840588047644,7840588047660) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (12872959/16777216:ℚ) (6571484998014,6571484998035) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (14970111/16777216:ℚ) (8347424093652,8347424093665) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (17067263/16777216:ℚ) (10275392899324,10275392899329) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw734,pw669,![pw759,pw760,pw761,pw762]⟩

private def pw763 := cornerPower qLo qHi (30831259/33554432:ℚ) (8744579827124,8744579827135) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (27888997/33554432:ℚ) (7459342923301,7459342923319) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (32083301/33554432:ℚ) (9314068755415,9314068755423) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw734,pw734,![pw763,pw764,pw765,pw765]⟩

private def shift_11111100 : Fin 3 → ℚ := ![(11115967/8388608:ℚ), (-517667/1048576:ℚ), (-1456469/2097152:ℚ)]

private def mixed_11111100 : ℚ := (53657/65536:ℚ)

private def form_11111100 : CornerBilinear := cornerBilinearOf 0 shift_11111100 mixed_11111100

private theorem check_11111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111100) (cross:=mixed_11111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111100) (ps:=profiles) box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt172 pt178 pt180 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw98,pw27,pw27] (by decide +kernel) (gx:=gap64Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw766 := cornerPower qLo qHi (16328435/16777216:ℚ) (9579360930311,9579360930316) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (15128845/16777216:ℚ) (8488145199157,8488145199170) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (17225997/16777216:ℚ) (10427273312474,10427273312480) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw0,pw734,![pw766,pw767,pw767,pw768]⟩

private def shift_11111101 : Fin 3 → ℚ := ![(6545163/8388608:ℚ), (135305/1048576:ℚ), (11249/524288:ℚ)]

private def mixed_11111101 : ℚ := (133/262144:ℚ)

private def form_11111101 : CornerBilinear := cornerBilinearOf 0 shift_11111101 mixed_11111101

private theorem check_11111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111101) (cross:=mixed_11111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111101) (ps:=profiles) box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt180 pt181 pt173 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw116,pw17,pw41] (by decide +kernel) (gx:=gap67Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private theorem check_1111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw769 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (30837493/33554432:ℚ) (8747382414483,8747382414494) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (25785611/33554432:ℚ) (6587550111684,6587550111706) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (34174219/33554432:ℚ) (10294337486010,10294337486015) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (27882763/33554432:ℚ) (7456700361993,7456700362010) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw669,pw769,![pw770,pw771,pw772,pw773]⟩

private def pw774 := cornerPower qLo qHi (15976091/16777216:ℚ) (9253809288213,9253809288221) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (14432613/16777216:ℚ) (7877405253386,7877405253402) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (16529765/16777216:ℚ) (9767240773471,9767240773475) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (15481189/16777216:ℚ) (8803596110661,8803596110672) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw734,pw769,![pw774,pw775,pw776,pw777]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw62.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111100 : Fin 3 → ℚ := ![(63558807/16777216:ℚ), (-843569/262144:ℚ), (-1840077/524288:ℚ)]

private def mixed_111111100 : ℚ := (515401/131072:ℚ)

private def form_111111100 : CornerBilinear := cornerBilinearOf 0 shift_111111100 mixed_111111100

private theorem check_111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111100) (cross:=mixed_111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111100) (ps:=profiles) box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt178 pt183 pt181 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw62,pw27,pw17] (by decide +kernel) (gx:=gap64Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw778 := cornerPower qLo qHi (33279865/33554432:ℚ) (9870617477416,9870617477420) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (29634695/33554432:ℚ) (8212817586647,8212817586661) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (33828999/33554432:ℚ) (10130003313470,10130003313474) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw734,pw0,![pw778,pw779,pw780,pw779]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw52.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111101 : Fin 3 → ℚ := ![(66063597/16777216:ℚ), (-3331661/1048576:ℚ), (-961785/262144:ℚ)]

private def mixed_111111101 : ℚ := (509719/131072:ℚ)

private def form_111111101 : CornerBilinear := cornerBilinearOf 0 shift_111111101 mixed_111111101

private theorem check_111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111101) (cross:=mixed_111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111101) (ps:=profiles) box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt183 pt179 pt184 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw116,pw27,pw52] (by decide +kernel) (gx:=gap64Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private theorem check_11111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def pw781 := cornerPower qLo qHi (33679935/33554432:ℚ) (10059346867953,10059346867956) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (31331777/33554432:ℚ) (8970647789973,8970647789983) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (33428929/33554432:ℚ) (9940782836754,9940782836757) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw0,pw769,![pw781,pw782,pw782,pw783]⟩

private def shift_111111110 : Fin 3 → ℚ := ![(1500515/1048576:ℚ), (-1098471/2097152:ℚ), (-757353/1048576:ℚ)]

private def mixed_111111110 : ℚ := (48929/65536:ℚ)

private def form_111111110 : CornerBilinear := cornerBilinearOf 0 shift_111111110 mixed_111111110

private theorem check_111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111110) (cross:=mixed_111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111110) (ps:=profiles) box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt181 pt184 pt182 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw52,pw18,pw27] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private def box_111111111 : RayRectangle := box_11111111.half true true

private def pw784 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw784,pw785,pw785,pw785]⟩

private def shift_111111111 : Fin 3 → ℚ := ![(12247595/4194304:ℚ), (-4224291/2097152:ℚ), (-2422829/1048576:ℚ)]

private def mixed_111111111 : ℚ := (153123/65536:ℚ)

private def form_111111111 : CornerBilinear := cornerBilinearOf 0 shift_111111111 mixed_111111111

private theorem check_111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111111) (cross:=mixed_111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111111) (ps:=profiles) box_111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt184 pt185 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw17,pw27,pw18] (by decide +kernel) (gx:=gap67Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private theorem check_11111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_split box_11111111 true check_111111110 check_111111111

private theorem check_1111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (23/200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)]]

def coeffs : Fin 11 → Fin 3 → ℚ := ![![(146656837/1000000000:ℚ), (40140753/100000000:ℚ), (451935633/1000000000:ℚ)], ![(127083169/1000000000:ℚ), (209719733/500000000:ℚ), (90695473/200000000:ℚ)], ![(127831359/1000000000:ℚ), (403701079/1000000000:ℚ), (234233781/500000000:ℚ)], ![(29559011/200000000:ℚ), (390854663/1000000000:ℚ), (230675141/500000000:ℚ)], ![(111336093/1000000000:ℚ), (427437439/1000000000:ℚ), (115306617/250000000:ℚ)], ![(4483857/31250000:ℚ), (391279429/1000000000:ℚ), (465237147/1000000000:ℚ)], ![(143663039/1000000000:ℚ), (193771719/500000000:ℚ), (468793523/1000000000:ℚ)], ![(1997337/15625000:ℚ), (387638067/1000000000:ℚ), (96906473/200000000:ℚ)], ![(27776581/250000000:ℚ), (423619329/1000000000:ℚ), (465274347/1000000000:ℚ)], ![(53772173/500000000:ℚ), (423710177/1000000000:ℚ), (468745477/1000000000:ℚ)], ![(54022101/500000000:ℚ), (203586687/500000000:ℚ), (60597803/125000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 11, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamThinStrip111100Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 11 → Fin 4 → ℚ := ![![(47/100:ℚ), (61/160:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (79/800:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (321/800:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(389/800:ℚ), (73/200:ℚ), (19/160:ℚ), (3/100:ℚ)], ![(389/800:ℚ), (321/800:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (23/200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (73/200:ℚ), (19/160:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (61/160:ℚ), (19/160:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (159/400:ℚ), (33/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (33/400:ℚ), (21/800:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (79/800:ℚ), (1/100:ℚ)]]
      let A : Fin 11 → Fin 3 → ℚ := ![![(146656837/1000000000:ℚ), (40140753/100000000:ℚ), (451935633/1000000000:ℚ)], ![(127083169/1000000000:ℚ), (209719733/500000000:ℚ), (90695473/200000000:ℚ)], ![(127831359/1000000000:ℚ), (403701079/1000000000:ℚ), (234233781/500000000:ℚ)], ![(29559011/200000000:ℚ), (390854663/1000000000:ℚ), (230675141/500000000:ℚ)], ![(111336093/1000000000:ℚ), (427437439/1000000000:ℚ), (115306617/250000000:ℚ)], ![(4483857/31250000:ℚ), (391279429/1000000000:ℚ), (465237147/1000000000:ℚ)], ![(143663039/1000000000:ℚ), (193771719/500000000:ℚ), (468793523/1000000000:ℚ)], ![(1997337/15625000:ℚ), (387638067/1000000000:ℚ), (96906473/200000000:ℚ)], ![(27776581/250000000:ℚ), (423619329/1000000000:ℚ), (465274347/1000000000:ℚ)], ![(53772173/500000000:ℚ), (423710177/1000000000:ℚ), (468745477/1000000000:ℚ)], ![(54022101/500000000:ℚ), (203586687/500000000:ℚ), (60597803/125000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 11,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamThinStrip111100Chart0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

