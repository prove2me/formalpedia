-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:39:17.709978+00:00
-- url     : https://prove2.me/submissions/07193988-a962-4943-a123-49564a8645a5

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

namespace HlawkaSeamThinStrip110111Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (99/320:ℚ), (61/320:ℚ), (3/100:ℚ)],![(217973341/1000000000:ℚ), (41628461/125000000:ℚ), (448998971/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (99/320:ℚ), (337/1600:ℚ), (1/100:ℚ)],![(218055359/1000000000:ℚ), (78777107/250000000:ℚ), (466836213/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (5/16:ℚ), (3/16:ℚ), (3/100:ℚ)],![(214761483/1000000000:ℚ), (42041003/125000000:ℚ), (448910493/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (133/400:ℚ), (3/16:ℚ), (1/100:ℚ)],![(7811743/40000000:ℚ), (337071123/1000000000:ℚ), (233817651/500000000:ℚ)]⟩,
  ⟨![(757/1600:ℚ), (99/320:ℚ), (3/16:ℚ), (3/100:ℚ)],![(21495177/100000000:ℚ), (41767241/125000000:ℚ), (225455151/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (99/320:ℚ), (3/16:ℚ), (21/1600:ℚ)],![(198227741/1000000000:ℚ), (19871001/62500000:ℚ), (483836243/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (99/320:ℚ), (61/320:ℚ), (1/100:ℚ)],![(49622159/250000000:ℚ), (315830201/1000000000:ℚ), (485681163/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (5/16:ℚ), (3/16:ℚ), (1/100:ℚ)],![(195402651/1000000000:ℚ), (318712699/1000000000:ℚ), (9717693/20000000:ℚ)]⟩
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (15637453/33554432:ℚ) (2981617944677,2981617944705) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (51471411/33554432:ℚ) (19702061976441,19702061976534) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (4343225/16777216:ℚ) (1174285002319,1174285002339) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (20822599/16777216:ℚ) (14082939703977,14082939704012) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (12731833/16777216:ℚ) (6457666134859,6457666134881) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3088451/16777216:ℚ) (684046397499,684046397514) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (13688765/16777216:ℚ) (7243686443164,7243686443182) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (19865667/16777216:ℚ) (13071026884934,13071026884961) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (312501/16777216:ℚ) (18122717508,18122717511) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (8076107/16777216:ℚ) (3138673520561,3138673520589) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (8701109/16777216:ℚ) (3532282365809,3532282365837) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (17089717/16777216:ℚ) (10296827446700,10296827446705) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(5925159/8388608:ℚ), (10114871/16777216:ℚ), (709177/2097152:ℚ)]

private def mixed_000 : ℚ := (1399103/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 0 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw21 := cornerPower qLo qHi (1416515/8388608:ℚ) (596576362626,596576362640) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (9069245/8388608:ℚ) (11316196635005,11316196635018) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (7707971/8388608:ℚ) (8744860790214,8744860790225) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw21,pw22,pw23,pw21]⟩

private def pw24 := cornerPower qLo qHi (2409627/16777216:ℚ) (461573677732,461573677745) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (14367589/16777216:ℚ) (7821228339551,7821228339566) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (10798235/16777216:ℚ) (4973822572967,4973822572993) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw26,pw26]⟩

private def pw27 := cornerPower qLo qHi (2125175/33554432:ℚ) (126081671032,126081671039) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (23040649/33554432:ℚ) (5511206143743,5511206143768) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (27290999/33554432:ℚ) (7207432582967,7207432582986) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (18902391/33554432:ℚ) (4026936715334,4026936715361) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw32.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def pw35 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_00100 : Fin 3 → ℚ := ![(6496869/8388608:ℚ), (2587017/4194304:ℚ), (228317/524288:ℚ)]

private def mixed_00100 : ℚ := (326311/2097152:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw34,pw35,pw36] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw37 := cornerPower qLo qHi (4290727/33554432:ℚ) (383955918755,383955918766) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (33458009/33554432:ℚ) (9954492348498,9954492348501) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (33650855/33554432:ℚ) (10045584212691,10045584212695) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw31,![pw37,pw38,pw39,pw37]⟩

private def pw40 := cornerPower qLo qHi (258295/8388608:ℚ) (40198703830,40198703834) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (4984585/8388608:ℚ) (4382298539342,4382298539370) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (7598327/8388608:ℚ) (8548523649569,8548523649581) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (4452599/8388608:ℚ) (3664496865633,3664496865661) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw31,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw45.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_001010 : Fin 3 → ℚ := ![(214753/262144:ℚ), (5414399/8388608:ℚ), (1288495/2097152:ℚ)]

private def mixed_001010 : ℚ := (141669/524288:ℚ)

private def form_001010 : CornerBilinear := cornerBilinearOf 0 shift_001010 mixed_001010

private theorem check_001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010) (cross:=mixed_001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010) (ps:=profiles) box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw47,pw48,pw49] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_001011 : RayRectangle := box_00101.half true true

private def box_0010110 : RayRectangle := box_001011.half false false

private def pw50 := cornerPower qLo qHi (1685465/33554432:ℚ) (87314409248,87314409254) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (31868967/33554432:ℚ) (9215640394414,9215640394422) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (35239897/33554432:ℚ) (10807755538867,10807755538875) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw50,pw51,pw52,pw50]⟩

private def pw53 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (2557409/33554432:ℚ) (169079768297,169079768305) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (26802719/33554432:ℚ) (7004119756407,7004119756427) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (31917537/33554432:ℚ) (9237911313194,9237911313202) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (10946017/33554432:ℚ) (1694047613049,1694047613072) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw53,pw31,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (521551/33554432:ℚ) (13604094423,13604094427) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (24644273/33554432:ℚ) (6131423662568,6131423662591) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (34075983/33554432:ℚ) (10247475139518,10247475139523) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (8910159/33554432:ℚ) (1222577674612,1222577674633) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw53,pw7,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw62.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap5Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_0010110 : Fin 3 → ℚ := ![(13807025/16777216:ℚ), (1515195/2097152:ℚ), (884753/1048576:ℚ)]

private def mixed_0010110 : ℚ := (142351/131072:ℚ)

private def form_0010110 : CornerBilinear := cornerBilinearOf 0 shift_0010110 mixed_0010110

private theorem check_0010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010110) (cross:=mixed_0010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010110) (ps:=profiles) box_0010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw64,pw65,pw66] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_0010111 : RayRectangle := box_001011.half false true

private def pw67 := cornerPower qLo qHi (1663/4194304:ℚ) (40581287,40581290) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (2095489/4194304:ℚ) (3329144825540,3329144825567) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (4195967/4194304:ℚ) (10006284948071,10006284948074) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (2098815/4194304:ℚ) (3337523784469,3337523784497) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw67,pw68,pw69,pw70]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_0010111 : Fin 3 → ℚ := ![(7887013/8388608:ℚ), (3686057/4194304:ℚ), (388655/262144:ℚ)]

private def mixed_0010111 : ℚ := (507991/262144:ℚ)

private def form_0010111 : CornerBilinear := cornerBilinearOf 0 shift_0010111 mixed_0010111

private theorem check_0010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010111) (cross:=mixed_0010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010111) (ps:=profiles) box_0010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt8 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw72,pw48,pw73] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw74 := cornerPower qLo qHi (285719/33554432:ℚ) (5241161541,5241161545) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (8674327/33554432:ℚ) (1171688534524,1171688534544) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (24880105/33554432:ℚ) (6224680199147,6224680199170) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (33268713/33554432:ℚ) (9865375538583,9865375538587) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw74,pw75,pw76,pw77]⟩

private def gap7Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(1947597/2097152:ℚ), (485067/524288:ℚ), (3283583/4194304:ℚ)]

private def mixed_00110 : ℚ := (891679/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 0 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw78,pw79,pw48] (by decide +kernel) (gx:=gap7Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw80 := cornerPower qLo qHi (657323/33554432:ℚ) (19630434525,19630434529) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (16119893/33554432:ℚ) (3128724884518,3128724884545) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (25823147/33554432:ℚ) (6602755528074,6602755528096) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw80,pw81,pw82,pw82]⟩

private def pw83 := cornerPower qLo qHi (15591/33554432:ℚ) (52181509,52181512) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (12567321/33554432:ℚ) (2108638384740,2108638384765) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (29375719/33554432:ℚ) (8099353764927,8099353764942) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (25181415/33554432:ℚ) (6344583297628,6344583297650) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw15,pw31,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_0011100 : Fin 3 → ℚ := ![(15583749/16777216:ℚ), (1813489/2097152:ℚ), (1905683/2097152:ℚ)]

private def mixed_0011100 : ℚ := (450263/524288:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw87,pw88,pw19] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw89 := cornerPower qLo qHi (260081/16777216:ℚ) (13546715083,13546715087) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (4454385/16777216:ℚ) (1222275615152,1222275615172) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (16517135/16777216:ℚ) (9755414974826,9755414974831) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (12322831/16777216:ℚ) (6131971401627,6131971401650) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw89,pw90,pw91,pw92]⟩

private def pw93 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_0011101 : Fin 3 → ℚ := ![(3930897/4194304:ℚ), (1830419/2097152:ℚ), (1022761/1048576:ℚ)]

private def mixed_0011101 : ℚ := (484123/524288:ℚ)

private def form_0011101 : CornerBilinear := cornerBilinearOf 0 shift_0011101 mixed_0011101

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011101) (cross:=mixed_0011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011101) (ps:=profiles) box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw94,pw48,pw19] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw95 := cornerPower qLo qHi (144651/4194304:ℚ) (48111441665,48111441670) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (668939/4194304:ℚ) (544943626047,544943626061) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (3525365/4194304:ℚ) (7592859453459,7592859453476) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (4049653/4194304:ℚ) (9458926575875,9458926575881) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw7,pw31,![pw95,pw96,pw97,pw98]⟩

private def gap8Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(14748519/16777216:ℚ), (697937/1048576:ℚ), (1225663/2097152:ℚ)]

private def mixed_0011110 : ℚ := (-229757/524288:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 0 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt13 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw16,pw88,pw64] (by decide +kernel) (gx:=gap8Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw100 := cornerPower qLo qHi (313361/33554432:ℚ) (6067276276,6067276279) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (8701969/33554432:ℚ) (1177611909892,1177611909912) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (29046767/33554432:ℚ) (7956073486486,7956073486501) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw31,pw31,![pw100,pw101,pw102,pw102]⟩

private def pw103 := cornerPower qLo qHi (1442923/33554432:ℚ) (68255565190,68255565195) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (5637227/33554432:ℚ) (591771882805,591771882820) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (32111509/33554432:ℚ) (9327051404915,9327051404922) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (27917205/33554432:ℚ) (7471304471731,7471304471749) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw31,pw7,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(3602883/4194304:ℚ), (1174391/2097152:ℚ), (373781/2097152:ℚ)]

private def mixed_00111110 : ℚ := (-593809/262144:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 0 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw107,pw64,pw78] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def pw108 := cornerPower qLo qHi (349901/4194304:ℚ) (195109141662,195109141670) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3844403/4194304:ℚ) (8710423847246,8710423847257) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw108,pw108,pw109,pw109]⟩

private def pw110 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_00111111 : Fin 3 → ℚ := ![(1747251/2097152:ℚ), (740867/2097152:ℚ), (28447/131072:ℚ)]

private def mixed_00111111 : ℚ := (-256219/131072:ℚ)

private def form_00111111 : CornerBilinear := cornerBilinearOf 0 shift_00111111 mixed_00111111

private theorem check_00111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111) (cross:=mixed_00111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111) (ps:=profiles) box_00111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw33,pw110,pw110] (by decide +kernel) (gx:=gap5Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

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

private def pw111 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw111,pw111,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (10091727/33554432:ℚ) (1489331227303,1489331227325) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (6685489/33554432:ℚ) (775441040503,775441040519) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (57017137/33554432:ℚ) (23171084254179,23171084254313) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw113,pw114,pw114,pw115]⟩

private def gap9Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw116 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw117 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(5925159/8388608:ℚ), (848201/8388608:ℚ), (709177/2097152:ℚ)]

private def mixed_010 : ℚ := (-4364085/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw79,pw73,pw117] (by decide +kernel) (gx:=gap9Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw118 := cornerPower qLo qHi (514641/8388608:ℚ) (119875770069,119875770075) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (3679663/8388608:ℚ) (2708760957069,2708760957096) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (12068271/8388608:ℚ) (17797253864395,17797253864467) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw118,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (11634637/33554432:ℚ) (1866044169763,1866044169787) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (5142579/33554432:ℚ) (511609745016,511609745029) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (21919795/33554432:ℚ) (5092361073740,5092361073766) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (38697011/33554432:ℚ) (12535821853462,12535821853484) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw121,pw122,pw123,pw124]⟩

private def gap10Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_0110 : Fin 3 → ℚ := ![(1747251/2097152:ℚ), (-446821/8388608:ℚ), (2482199/4194304:ℚ)]

private def mixed_0110 : ℚ := (-6151863/4194304:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 0 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt20 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw16,pw35,pw125] (by decide +kernel) (gx:=gap10Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def pw126 := cornerPower qLo qHi (8847117/16777216:ℚ) (3626687982658,3626687982686) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (7930099/16777216:ℚ) (3049213010799,3049213010826) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (24707315/16777216:ℚ) (18468905593197,18468905593276) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw126,pw127,pw127,pw128]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(87517/131072:ℚ), (2329011/8388608:ℚ), (-3161031/8388608:ℚ)]

private def mixed_0111 : ℚ := (986783/2097152:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw16,pw36,pw129] (by decide +kernel) (gx:=gap11Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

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

private def box_10000 : RayRectangle := box_1000.half true false

private def pw130 := cornerPower qLo qHi (73779/16777216:ℚ) (1838995956,1838995959) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (12509133/16777216:ℚ) (6279555074928,6279555074951) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (21045299/16777216:ℚ) (14322410193010,14322410193048) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw130,pw131,pw132,pw130]⟩

private def pw133 := cornerPower qLo qHi (1829781/33554432:ℚ) (99457237390,99457237396) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (10218389/33554432:ℚ) (1519067035350,1519067035372) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (40113259/33554432:ℚ) (13270732991757,13270732991785) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (14947435/33554432:ℚ) (2775797424588,2775797424615) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw133,pw134,pw135,pw136]⟩

private def gap12Cap : ℚ := 4*(pw31.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw31 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw137 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(15118359/16777216:ℚ), (6716447/8388608:ℚ), (2046041/4194304:ℚ)]

private def mixed_10000 : ℚ := (-152589/1048576:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 0 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt26 pt12 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw110,pw137,pw73] (by decide +kernel) (gx:=gap1Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw138 := cornerPower qLo qHi (772127/33554432:ℚ) (25335792859,25335792863) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (17549343/33554432:ℚ) (3579731424576,3579731424604) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (49559521/33554432:ℚ) (18554810536313,18554810536393) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw138,pw139,pw140,pw138]⟩

private def pw141 := cornerPower qLo qHi (5019379/33554432:ℚ) (492320132261,492320132274) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (45312269/33554432:ℚ) (16098432395542,16098432395597) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (11757837/33554432:ℚ) (1897459367725,1897459367749) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw141,pw141,pw142,pw143]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw32.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw144 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(18429607/16777216:ℚ), (4340591/4194304:ℚ), (-1265207/4194304:ℚ)]

private def mixed_10001 : ℚ := (-2269913/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 0 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw62,pw144,pw17] (by decide +kernel) (gx:=gap1Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def box_10010000 : RayRectangle := box_1001000.half true false

private def pw145 := cornerPower qLo qHi (313929/33554432:ℚ) (6084716268,6084716271) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (14993993/33554432:ℚ) (2789513494848,2789513494875) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (35337655/33554432:ℚ) (10855313614679,10855313614688) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (16463287/33554432:ℚ) (3235018348860,3235018348887) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw44,![pw145,pw146,pw147,pw148]⟩

private def pw149 := cornerPower qLo qHi (903341/16777216:ℚ) (97474614436,97474614442) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (4049069/16777216:ℚ) (1050751629566,1050751629585) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (16922451/16777216:ℚ) (10137552118284,10137552118287) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (11679571/16777216:ℚ) (5632438853796,5632438853821) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw44,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap14Cap : ℚ := 4*(pw153.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw153 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010000 : Fin 3 → ℚ := ![(3930897/4194304:ℚ), (1830419/2097152:ℚ), (-1197231/1048576:ℚ)]

private def mixed_10010000 : ℚ := (-959287/262144:ℚ)

private def form_10010000 : CornerBilinear := cornerBilinearOf 0 shift_10010000 mixed_10010000

private theorem check_10010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010000) (cross:=mixed_10010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010000) (ps:=profiles) box_10010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt30 pt16 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw16,pw65,pw62] (by decide +kernel) (gx:=gap2Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_10010001 : RayRectangle := box_1001000.half true true

private def pw154 := cornerPower qLo qHi (358771/16777216:ℚ) (22556258075,22556258078) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (6650227/16777216:ℚ) (2306905688648,2306905688674) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (18515597/16777216:ℚ) (11691349538185,11691349538200) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (8029837/16777216:ℚ) (3110220155568,3110220155595) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw31,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (1267519/16777216:ℚ) (166741566817,166741566825) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (3364671/16777216:ℚ) (783518328197,783518328214) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (17606849/16777216:ℚ) (10795023142970,10795023142979) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (11315393/16777216:ℚ) (5356631392176,5356631392201) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw15,pw31,![pw158,pw159,pw160,pw161]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw99.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw162 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw163 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_10010001 : Fin 3 → ℚ := ![(227045/262144:ℚ), (1513147/2097152:ℚ), (-4523/1048576:ℚ)]

private def mixed_10010001 : ℚ := (-324743/262144:ℚ)

private def form_10010001 : CornerBilinear := cornerBilinearOf 0 shift_10010001 mixed_10010001

private theorem check_10010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010001) (cross:=mixed_10010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010001) (ps:=profiles) box_10010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw17,pw162,pw163] (by decide +kernel) (gx:=gap2Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_split box_1001000 true check_10010000 check_10010001

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw164 := cornerPower qLo qHi (2129523/16777216:ℚ) (379472301900,379472301911) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (18841997/16777216:ℚ) (12019689788002,12019689788019) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (10453389/16777216:ℚ) (4724427537001,4724427537028) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw164,pw164,pw165,pw166]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw45.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw167 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw168 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1001001 : Fin 3 → ℚ := ![(14760459/16777216:ℚ), (2988577/4194304:ℚ), (-238625/2097152:ℚ)]

private def mixed_1001001 : ℚ := (-611769/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 0 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt27 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw167,pw168,pw87] (by decide +kernel) (gx:=gap2Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def box_1001010000 : RayRectangle := box_100101000.half true false

private def pw169 := cornerPower qLo qHi (299727/8388608:ℚ) (50888103640,50888103644) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (2134735/8388608:ℚ) (1142836201508,1142836201527) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (8351025/8388608:ℚ) (9929082941366,9929082941369) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (5991729/8388608:ℚ) (5866474207167,5866474207191) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw153,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (453161/8388608:ℚ) (97984930866,97984930872) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (1239593/8388608:ℚ) (482869801150,482869801163) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (8197591/8388608:ℚ) (9641499514827,9641499514832) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (6886871/8388608:ℚ) (7315087214599,7315087214617) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw31,pw153,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap17Cap : ℚ := 4*(pw177.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010000 : Fin 3 → ℚ := ![(3602883/4194304:ℚ), (1174391/2097152:ℚ), (57949/65536:ℚ)]

private def mixed_1001010000 : ℚ := (309025/65536:ℚ)

private def form_1001010000 : CornerBilinear := cornerBilinearOf 0 shift_1001010000 mixed_1001010000

private theorem check_1001010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010000) (cross:=mixed_1001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010000) (ps:=profiles) box_1001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt35 pt19 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw33,pw64,pw79] (by decide +kernel) (gx:=gap3Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1001010001 : RayRectangle := box_100101000.half true true

private def pw178 := cornerPower qLo qHi (2329739/33554432:ℚ) (145851830917,145851830924) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (4426891/33554432:ℚ) (403446592473,403446592485) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (33321845/33554432:ℚ) (9890359169048,9890359169052) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (27030389/33554432:ℚ) (7098651110649,7098651110668) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw31,pw44,![pw178,pw179,pw180,pw181]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw93.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010001 : Fin 3 → ℚ := ![(3694313/4194304:ℚ), (1392737/2097152:ℚ), (6117/32768:ℚ)]

private def mixed_1001010001 : ℚ := (90679/65536:ℚ)

private def form_1001010001 : CornerBilinear := cornerBilinearOf 0 shift_1001010001 mixed_1001010001

private theorem check_1001010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010001) (cross:=mixed_1001010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010001) (ps:=profiles) box_1001010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt31 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw33,pw48,pw79] (by decide +kernel) (gx:=gap3Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_100101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101000 :=
  adaptiveCornerCheck_split box_100101000 true check_1001010000 check_1001010001

private def box_100101001 : RayRectangle := box_10010100.half true true

private def pw182 := cornerPower qLo qHi (120955/1048576:ℚ) (326094200279,326094200290) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (1058693/1048576:ℚ) (10153353268009,10153353268013) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (796549/1048576:ℚ) (6468080579640,6468080579662) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw31,pw31,![pw182,pw182,pw183,pw184]⟩

private def shift_100101001 : Fin 3 → ℚ := ![(8138853/8388608:ℚ), (18645/16384:ℚ), (-652355/524288:ℚ)]

private def mixed_100101001 : ℚ := (-812465/131072:ℚ)

private def form_100101001 : CornerBilinear := cornerBilinearOf 0 shift_100101001 mixed_100101001

private theorem check_100101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101001) (cross:=mixed_100101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101001) (ps:=profiles) box_100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw32,pw65,pw72] (by decide +kernel) (gx:=gap3Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def pw185 := cornerPower qLo qHi (1030605/16777216:ℚ) (120120078851,120120078857) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (2079181/16777216:ℚ) (365352650542,365352650553) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (15746611/16777216:ℚ) (9044020731492,9044020731501) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (14698035/16777216:ℚ) (8108248941864,8108248941879) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw44,pw7,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (2491893/33554432:ℚ) (162266119390,162266119397) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (3540469/33554432:ℚ) (283129035025,283129035035) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (32111115/33554432:ℚ) (9326870021610,9326870021617) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (28965387/33554432:ℚ) (7920772934297,7920772934313) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw44,pw153,![pw189,pw190,pw191,pw192]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw99.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101000 : Fin 3 → ℚ := ![(14097719/16777216:ℚ), (430289/1048576:ℚ), (32643/524288:ℚ)]

private def mixed_10010101000 : ℚ := (-30481/16384:ℚ)

private def form_10010101000 : CornerBilinear := cornerBilinearOf 0 shift_10010101000 mixed_10010101000

private theorem check_10010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101000) (cross:=mixed_10010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101000) (ps:=profiles) box_10010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt36 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw46,pw64,pw88] (by decide +kernel) (gx:=gap19Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw193 := cornerPower qLo qHi (2955965/33554432:ℚ) (212708260568,212708260576) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (32695619/33554432:ℚ) (9597382480195,9597382480200) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (28501315/33554432:ℚ) (7720580282689,7720580282705) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw44,pw44,![pw193,pw193,pw194,pw195]⟩

private def shift_10010101001 : Fin 3 → ℚ := ![(14017123/16777216:ℚ), (19769/65536:ℚ), (113239/524288:ℚ)]

private def mixed_10010101001 : ℚ := (53023/32768:ℚ)

private def form_10010101001 : CornerBilinear := cornerBilinearOf 0 shift_10010101001 mixed_10010101001

private theorem check_10010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101001) (cross:=mixed_10010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101001) (ps:=profiles) box_10010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw63,pw64,pw78] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def pw196 := cornerPower qLo qHi (3274683/33554432:ℚ) (250188649746,250188649755) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (2226107/33554432:ℚ) (135703506441,135703506448) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (31328325/33554432:ℚ) (8969081347097,8969081347107) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (30279749/33554432:ℚ) (8497955321613,8497955321626) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw7,pw153,![pw196,pw197,pw198,pw199]⟩

private def gap20Cap : ℚ := 4*(pw153.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw153 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101010 : Fin 3 → ℚ := ![(1747251/2097152:ℚ), (155289/524288:ℚ), (48813/524288:ℚ)]

private def mixed_10010101010 : ℚ := (-5599/4096:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 0 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt20 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw45,pw110,pw35] (by decide +kernel) (gx:=gap20Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def pw200 := cornerPower qLo qHi (1894347/16777216:ℚ) (315230222665,315230222675) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (845771/16777216:ℚ) (87813905146,87813905152) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (15931445/16777216:ℚ) (9212855289637,9212855289645) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (14882869/16777216:ℚ) (8270452483028,8270452483042) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw7,pw44,![pw200,pw201,pw202,pw203]⟩

private def shift_10010101011 : Fin 3 → ℚ := ![(438017/524288:ℚ), (315725/1048576:ℚ), (10277/524288:ℚ)]

private def mixed_10010101011 : ℚ := (-49939/32768:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 0 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw45,pw64,pw88] (by decide +kernel) (gx:=gap20Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def box_10010101100 : RayRectangle := box_1001010110.half true false

private def pw204 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (3384569/33554432:ℚ) (263625019870,263625019879) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (4433145/33554432:ℚ) (404350332398,404350332409) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (33315591/33554432:ℚ) (9887417213880,9887417213884) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (25975559/33554432:ℚ) (6664628739186,6664628739207) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw31,pw204,![pw205,pw206,pw207,pw208]⟩

private def pw209 := cornerPower qLo qHi (1727191/16777216:ℚ) (272295504641,272295504651) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (1202903/16777216:ℚ) (153471379249,153471379256) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (16622889/16777216:ℚ) (9854598293175,9854598293179) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (14001449/16777216:ℚ) (7507685787383,7507685787401) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw44,pw204,![pw209,pw210,pw211,pw212]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw99.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101100 : Fin 3 → ℚ := ![(13079033/16777216:ℚ), (-172619/262144:ℚ), (145571/131072:ℚ)]

private def mixed_10010101100 : ℚ := (556413/32768:ℚ)

private def form_10010101100 : CornerBilinear := cornerBilinearOf 0 shift_10010101100 mixed_10010101100

private theorem check_10010101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101100) (cross:=mixed_10010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101100) (ps:=profiles) box_10010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt44 pt41 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw63,pw64,pw78] (by decide +kernel) (gx:=gap19Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_10010101101 : RayRectangle := box_1001010110.half true true

private def pw213 := cornerPower qLo qHi (4482359/33554432:ℚ) (411488047667,411488047678) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (2385207/33554432:ℚ) (151393876221,151393876229) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (33266377/33554432:ℚ) (9864277644279,9864277644282) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (26974921/33554432:ℚ) (7075577039731,7075577039751) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw44,pw31,![pw213,pw214,pw215,pw216]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw71.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw71 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101101 : Fin 3 → ℚ := ![(8981455/8388608:ℚ), (2604721/1048576:ℚ), (-1045675/524288:ℚ)]

private def mixed_10010101101 : ℚ := (-270993/16384:ℚ)

private def form_10010101101 : CornerBilinear := cornerBilinearOf 0 shift_10010101101 mixed_10010101101

private theorem check_10010101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101101) (cross:=mixed_10010101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101101) (ps:=profiles) box_10010101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt38 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw63,pw48,pw79] (by decide +kernel) (gx:=gap19Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_1001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_split box_1001010110 true check_10010101100 check_10010101101

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def box_100101011100 : RayRectangle := box_10010101110.half true false

private def pw217 := cornerPower qLo qHi (844181/8388608:ℚ) (262657186538,262657186547) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (582037/8388608:ℚ) (145693994569,145693994576) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (8068715/8388608:ℚ) (9402364357865,9402364357872) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (7282283/8388608:ℚ) (7991860262503,7991860262518) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw153,pw44,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (241549/2097152:ℚ) (325323250992,325323251003) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (110477/2097152:ℚ) (94156531051,94156531057) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (2052211/2097152:ℚ) (9662485045054,9662485045059) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1790067/2097152:ℚ) (7780669922366,7780669922382) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw153,pw204,![pw221,pw222,pw223,pw224]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw93.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011100 : Fin 3 → ℚ := ![(13935139/16777216:ℚ), (82815/524288:ℚ), (46585/524288:ℚ)]

private def mixed_100101011100 : ℚ := (10357/16384:ℚ)

private def form_100101011100 : CornerBilinear := cornerBilinearOf 0 shift_100101011100 mixed_100101011100

private theorem check_100101011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011100) (cross:=mixed_100101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011100) (ps:=profiles) box_100101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt45 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw71,pw64,pw78] (by decide +kernel) (gx:=gap23Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_100101011101 : RayRectangle := box_10010101110.half true true

private def pw225 := cornerPower qLo qHi (4505915/33554432:ℚ) (414920762043,414920762055) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (1360187/33554432:ℚ) (62157342585,62157342591) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (33242821/33554432:ℚ) (9853209103832,9853209103836) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (27999941/33554432:ℚ) (7506429294561,7506429294578) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw153,pw31,![pw225,pw226,pw227,pw228]⟩

private def shift_100101011101 : Fin 3 → ℚ := ![(13264885/16777216:ℚ), (-261663/131072:ℚ), (270003/524288:ℚ)]

private def mixed_100101011101 : ℚ := (193423/8192:ℚ)

private def form_100101011101 : CornerBilinear := cornerBilinearOf 0 shift_100101011101 mixed_100101011101

private theorem check_100101011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011101) (cross:=mixed_100101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011101) (ps:=profiles) box_100101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw71,pw64,pw78] (by decide +kernel) (gx:=gap23Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_10010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_split box_10010101110 true check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def pw229 := cornerPower qLo qHi (4345927/33554432:ℚ) (391814366078,391814366090) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (1200199/33554432:ℚ) (50974982153,50974982158) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (32354233/33554432:ℚ) (9439039910247,9439039910254) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (29208505/33554432:ℚ) (8026403097457,8026403097472) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw7,pw204,![pw229,pw230,pw231,pw232]⟩

private def gap24Cap : ℚ := 4*(pw177.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011110 : Fin 3 → ℚ := ![(3525747/4194304:ℚ), (31333/65536:ℚ), (-32945/524288:ℚ)]

private def mixed_100101011110 : ℚ := (-69173/16384:ℚ)

private def form_100101011110 : CornerBilinear := cornerBilinearOf 0 shift_100101011110 mixed_100101011110

private theorem check_100101011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011110) (cross:=mixed_100101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011110) (ps:=profiles) box_100101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt43 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw71,pw64,pw88] (by decide +kernel) (gx:=gap24Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def pw233 := cornerPower qLo qHi (4098861/33554432:ℚ) (357101619170,357101619181) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1477421/33554432:ℚ) (70860064687,70860064692) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (32601299/33554432:ℚ) (9553537559719,9553537559725) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (28931283/33554432:ℚ) (7905996728485,7905996728501) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw177,pw204,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (4678133/33554432:ℚ) (440335321865,440335321877) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (1008117/33554432:ℚ) (38664138868,38664138873) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (33070603/33554432:ℚ) (9772426409741,9772426409745) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (28352011/33554432:ℚ) (7656575993854,7656575993871) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw177,pw31,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw242 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw242.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw242 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111110 : Fin 3 → ℚ := ![(13996517/16777216:ℚ), (-78755/131072:ℚ), (6875/524288:ℚ)]

private def mixed_1001010111110 : ℚ := (61859/8192:ℚ)

private def form_1001010111110 : CornerBilinear := cornerBilinearOf 0 shift_1001010111110 mixed_1001010111110

private theorem check_1001010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111110) (cross:=mixed_1001010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111110) (ps:=profiles) box_1001010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw99,pw64,pw78] (by decide +kernel) (gx:=gap25Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private def pw243 := cornerPower qLo qHi (4953935/33554432:ℚ) (482185124269,482185124282) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (759631/33554432:ℚ) (24688992111,24688992115) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (32794801/33554432:ℚ) (9643567388260,9643567388265) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (28600497/33554432:ℚ) (7763206666378,7763206666395) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw7,pw31,![pw243,pw244,pw245,pw246]⟩

private def gap26Cap : ℚ := 4*(pw241.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw241 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010111111 : Fin 3 → ℚ := ![(14255313/16777216:ℚ), (50643/131072:ℚ), (-10465/65536:ℚ)]

private def mixed_1001010111111 : ℚ := (-449/128:ℚ)

private def form_1001010111111 : CornerBilinear := cornerBilinearOf 0 shift_1001010111111 mixed_1001010111111

private theorem check_1001010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111111) (cross:=mixed_1001010111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111111) (ps:=profiles) box_1001010111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw99,pw64,pw78] (by decide +kernel) (gx:=gap26Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_100101011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 false check_1001010111110 check_1001010111111

private theorem check_10010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 true check_100101011110 check_100101011111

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

private def pw247 := cornerPower qLo qHi (5991407/33554432:ℚ) (651774947324,651774947339) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (1797103/33554432:ℚ) (96656762887,96656762893) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (35951633/33554432:ℚ) (11155763878866,11155763878877) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (23368721/33554432:ℚ) (5636100116121,5636100116145) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw31,pw15,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(3522205/4194304:ℚ), (1158469/2097152:ℚ), (-210267/1048576:ℚ)]

private def mixed_10010110 : ℚ := (-396839/262144:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 0 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt38 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw251,pw162,pw19] (by decide +kernel) (gx:=gap3Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw252 := cornerPower qLo qHi (3540473/16777216:ℚ) (849388626059,849388626076) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (394745/16777216:ℚ) (26244717341,26244717345) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (17431047/16777216:ℚ) (10624684644441,10624684644449) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (12188167/16777216:ℚ) (6026102676027,6026102676051) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw44,pw15,![pw252,pw253,pw254,pw255]⟩

private def shift_100101110 : Fin 3 → ℚ := ![(14759385/16777216:ℚ), (914517/1048576:ℚ), (-979175/2097152:ℚ)]

private def mixed_100101110 : ℚ := (-119435/32768:ℚ)

private def form_100101110 : CornerBilinear := cornerBilinearOf 0 shift_100101110 mixed_100101110

private theorem check_100101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110) (cross:=mixed_100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110) (ps:=profiles) box_100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt54 pt46 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw45,pw47,pw72] (by decide +kernel) (gx:=gap19Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def box_10010111100 : RayRectangle := box_1001011110.half false false

private def box_100101111000 : RayRectangle := box_10010111100.half true false

private def pw256 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (5229753/33554432:ℚ) (525423339624,525423339637) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (2084025/33554432:ℚ) (122234222089,122234222095) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (33567559/33554432:ℚ) (10006201321863,10006201321866) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (26227527/33554432:ℚ) (6767384031600,6767384031620) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw44,pw256,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (5538469/33554432:ℚ) (575424674290,575424674304) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1344165/33554432:ℚ) (61000888858,61000888863) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (33258843/33554432:ℚ) (9860737054423,9860737054427) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (26967387/33554432:ℚ) (7072445118651,7072445118670) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw153,pw256,![pw261,pw262,pw263,pw264]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw45.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101111000 : Fin 3 → ℚ := ![(17518601/16777216:ℚ), (410343/131072:ℚ), (-396713/262144:ℚ)]

private def mixed_100101111000 : ℚ := (-35645/2048:ℚ)

private def form_100101111000 : CornerBilinear := cornerBilinearOf 0 shift_100101111000 mixed_100101111000

private theorem check_100101111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111000) (cross:=mixed_100101111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111000) (ps:=profiles) box_100101111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt56 pt49 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw71,pw48,pw79] (by decide +kernel) (gx:=gap23Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_100101111001 : RayRectangle := box_10010111100.half true true

private def pw265 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (1452291/8388608:ℚ) (620633334156,620633334171) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (403715/8388608:ℚ) (81588624570,81588624576) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (8509181/8388608:ℚ) (10228769166065,10228769166069) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (6412029/8388608:ℚ) (6531963006822,6531963006844) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw44,pw265,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower qLo qHi (6338319/33554432:ℚ) (712594556028,712594556044) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (1095439/33554432:ℚ) (44105164551,44105164556) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (33507569/33554432:ℚ) (9977873041930,9977873041933) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (26167537/33554432:ℚ) (6742866846549,6742866846570) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw153,pw265,![pw270,pw271,pw272,pw273]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (3/16:ℚ) pw63.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw63 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101111001 : Fin 3 → ℚ := ![(4007869/4194304:ℚ), (1317767/524288:ℚ), (-496001/524288:ℚ)]

private def mixed_100101111001 : ℚ := (-220439/16384:ℚ)

private def form_100101111001 : CornerBilinear := cornerBilinearOf 0 shift_100101111001 mixed_100101111001

private theorem check_100101111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111001) (cross:=mixed_100101111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111001) (ps:=profiles) box_100101111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw99,pw48,pw72] (by decide +kernel) (gx:=gap23Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_10010111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111100 :=
  adaptiveCornerCheck_split box_10010111100 true check_100101111000 check_100101111001

private def box_10010111101 : RayRectangle := box_1001011110.half false true

private def box_100101111010 : RayRectangle := box_10010111101.half false false

private def pw274 := cornerPower qLo qHi (6562567/33554432:ℚ) (752965176032,752965176048) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (795399/33554432:ℚ) (26556733397,26556733401) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (33283321/33554432:ℚ) (9872242160586,9872242160590) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (26467577/33554432:ℚ) (6865817719107,6865817719127) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw177,pw265,![pw274,pw275,pw276,pw277]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw45.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101111010 : Fin 3 → ℚ := ![(15799793/16777216:ℚ), (96993/131072:ℚ), (-55493/65536:ℚ)]

private def mixed_100101111010 : ℚ := (-26015/8192:ℚ)

private def form_100101111010 : CornerBilinear := cornerBilinearOf 0 shift_100101111010 mixed_100101111010

private theorem check_100101111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111010) (cross:=mixed_100101111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111010) (ps:=profiles) box_100101111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt59 pt52 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw99,pw64,pw78] (by decide +kernel) (gx:=gap25Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_100101111011 : RayRectangle := box_10010111101.half false true

private def box_1001011110110 : RayRectangle := box_100101111011.half true false

private def pw278 := cornerPower qLo qHi (2768837/16777216:ℚ) (575293766154,575293766168) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (409541/16777216:ℚ) (27820875133,27820875137) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (16629819/16777216:ℚ) (9861110641116,9861110641120) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (13746235/16777216:ℚ) (7291946542599,7291946542618) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw177,pw256,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (1406477/8388608:ℚ) (589889704952,589889704967) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (95757/8388608:ℚ) (8340261034,8340261038) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (8292851/8388608:ℚ) (9819679581474,9819679581478) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (6982131/8388608:ℚ) (7476106260444,7476106260461) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw7,pw256,![pw282,pw283,pw284,pw285]⟩

private def shift_1001011110110 : Fin 3 → ℚ := ![(14511173/16777216:ℚ), (-381965/131072:ℚ), (-147685/524288:ℚ)]

private def mixed_1001011110110 : ℚ := (11723/512:ℚ)

private def form_1001011110110 : CornerBilinear := cornerBilinearOf 0 shift_1001011110110 mixed_1001011110110

private theorem check_1001011110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011110110) (cross:=mixed_1001011110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011110110) (ps:=profiles) box_1001011110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt61 pt53 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw93,pw64,pw78] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_1001011110111 : RayRectangle := box_100101111011.half true true

private def pw286 := cornerPower qLo qHi (6561807/33554432:ℚ) (752826972541,752826972557) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (270351/33554432:ℚ) (4801432052,4801432056) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (33284081/33554432:ℚ) (9872599453687,9872599453691) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (26992625/33554432:ℚ) (7082938694149,7082938694169) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw7,pw265,![pw286,pw287,pw288,pw289]⟩

private def shift_1001011110111 : Fin 3 → ℚ := ![(15830803/16777216:ℚ), (-67765/65536:ℚ), (-411611/524288:ℚ)]

private def mixed_1001011110111 : ℚ := (44497/4096:ℚ)

private def form_1001011110111 : CornerBilinear := cornerBilinearOf 0 shift_1001011110111 mixed_1001011110111

private theorem check_1001011110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011110111) (cross:=mixed_1001011110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011110111) (ps:=profiles) box_1001011110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt60 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw93,pw64,pw79] (by decide +kernel) (gx:=gap26Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_100101111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111011 :=
  adaptiveCornerCheck_split box_100101111011 true check_1001011110110 check_1001011110111

private theorem check_10010111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111101 :=
  adaptiveCornerCheck_split box_10010111101 false check_100101111010 check_100101111011

private theorem check_1001011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011110 :=
  adaptiveCornerCheck_split box_1001011110 false check_10010111100 check_10010111101

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def box_10010111110 : RayRectangle := box_1001011111.half false false

private def pw290 := cornerPower qLo qHi (1929841/8388608:ℚ) (973928471816,973928471834) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (94833/8388608:ℚ) (8213065754,8213065757) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (8555919/8388608:ℚ) (10317960228543,10317960228548) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (6196623/8388608:ℚ) (6187600043792,6187600043815) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw153,pw15,![pw290,pw291,pw292,pw293]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw46.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111110 : Fin 3 → ℚ := ![(7190333/8388608:ℚ), (161461/262144:ℚ), (-110433/262144:ℚ)]

private def mixed_10010111110 : ℚ := (-109263/32768:ℚ)

private def form_10010111110 : CornerBilinear := cornerBilinearOf 0 shift_10010111110 mixed_10010111110

private theorem check_10010111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111110) (cross:=mixed_10010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111110) (ps:=profiles) box_10010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt55 pt59 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw99,pw65,pw19] (by decide +kernel) (gx:=gap23Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_10010111111 : RayRectangle := box_1001011111.half false true

private def box_100101111110 : RayRectangle := box_10010111111.half false false

private def pw294 := cornerPower qLo qHi (4037225/16777216:ℚ) (1045884303757,1045884303776) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (105065/16777216:ℚ) (3220420765,3220420768) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (16934295/16777216:ℚ) (10148800139076,10148800139080) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (12477847/16777216:ℚ) (6254680665489,6254680665511) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw177,pw15,![pw294,pw295,pw296,pw297]⟩

private def shift_100101111110 : Fin 3 → ℚ := ![(3729641/4194304:ℚ), (215205/131072:ℚ), (-594145/1048576:ℚ)]

private def mixed_100101111110 : ℚ := (-65419/8192:ℚ)

private def form_100101111110 : CornerBilinear := cornerBilinearOf 0 shift_100101111110 mixed_100101111110

private theorem check_100101111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111110) (cross:=mixed_100101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111110) (ps:=profiles) box_100101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt64 pt60 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw99,pw48,pw72] (by decide +kernel) (gx:=gap25Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_100101111111 : RayRectangle := box_10010111111.half false true

private def pw298 := cornerPower qLo qHi (8464749/33554432:ℚ) (1127138218337,1127138218356) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (76141/33554432:ℚ) (644393302,644393305) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (33478291/33554432:ℚ) (9964058247264,9964058247267) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (25089683/33554432:ℚ) (6307990162323,6307990162345) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw298,pw299,pw300,pw301]⟩

private def shift_100101111111 : Fin 3 → ℚ := ![(15924235/16777216:ℚ), (1436081/262144:ℚ), (-427183/524288:ℚ)]

private def mixed_100101111111 : ℚ := (-391059/16384:ℚ)

private def form_100101111111 : CornerBilinear := cornerBilinearOf 0 shift_100101111111 mixed_100101111111

private theorem check_100101111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111111) (cross:=mixed_100101111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111111) (ps:=profiles) box_100101111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt65 pt63 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw93,pw48,pw72] (by decide +kernel) (gx:=gap26Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_10010111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111111 :=
  adaptiveCornerCheck_split box_10010111111 false check_100101111110 check_100101111111

private theorem check_1001011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011111 :=
  adaptiveCornerCheck_split box_1001011111 false check_10010111110 check_10010111111

private theorem check_100101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_split box_100101111 true check_1001011110 check_1001011111

private theorem check_10010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw302 := cornerPower qLo qHi (4468867/16777216:ℚ) (1228579982686,1228579982707) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (274563/16777216:ℚ) (14761603291,14761603294) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (20696957/16777216:ℚ) (13948494767543,13948494767577) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (8114045/16777216:ℚ) (3162074466051,3162074466079) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(16256683/16777216:ℚ), (3254129/4194304:ℚ), (-986737/2097152:ℚ)]

private def mixed_100110 : ℚ := (-744545/524288:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 0 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt34 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw116,pw306,pw94] (by decide +kernel) (gx:=gap2Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw307 := cornerPower qLo qHi (6062383/16777216:ℚ) (1992164900485,1992164900509) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (229073/16777216:ℚ) (11077647172,11077647175) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (19103441/16777216:ℚ) (12285101204583,12285101204603) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (8617681/16777216:ℚ) (3478753213096,3478753213124) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw31,pw3,![pw307,pw308,pw309,pw310]⟩

private def shift_1001110 : Fin 3 → ℚ := ![(8320739/8388608:ℚ), (909731/1048576:ℚ), (-1696863/2097152:ℚ)]

private def mixed_1001110 : ℚ := (-1454671/524288:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 0 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt67 pt54 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw63,pw34,pw163] (by decide +kernel) (gx:=gap3Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half false false

private def pw311 := cornerPower qLo qHi (1677693/4194304:ℚ) (2340282443045,2340282443070) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (157315/4194304:ℚ) (54956388422,54956388427) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (4613763/4194304:ℚ) (11630814272204,11630814272219) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (2254467/4194304:ℚ) (3738253216085,3738253216113) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw44,pw3,![pw311,pw312,pw313,pw314]⟩

private def pw315 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_10011110 : Fin 3 → ℚ := ![(1894321/2097152:ℚ), (41569/262144:ℚ), (-2353533/4194304:ℚ)]

private def mixed_10011110 : ℚ := (-207239/262144:ℚ)

private def form_10011110 : CornerBilinear := cornerBilinearOf 0 shift_10011110 mixed_10011110

private theorem check_10011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011110) (cross:=mixed_10011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011110) (ps:=profiles) box_10011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt68 pt55 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw167,pw99,pw315,pw62] (by decide +kernel) (gx:=gap19Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_10011111 : RayRectangle := box_1001111.half false true

private def pw316 := cornerPower qLo qHi (7288725/16777216:ℚ) (2667689457453,2667689457480) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (1099883/16777216:ℚ) (133167279190,133167279197) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (17877099/16777216:ℚ) (11058818934773,11058818934784) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (9488491/16777216:ℚ) (4052152017016,4052152017043) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_10011111 : Fin 3 → ℚ := ![(901573/1048576:ℚ), (-140781/262144:ℚ), (-1918397/4194304:ℚ)]

private def mixed_10011111 : ℚ := (227897/262144:ℚ)

private def form_10011111 : CornerBilinear := cornerBilinearOf 0 shift_10011111 mixed_10011111

private theorem check_10011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011111) (cross:=mixed_10011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011111) (ps:=profiles) box_10011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt69 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw320,pw71,pw162,pw62] (by decide +kernel) (gx:=gap20Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 false check_10011110 check_10011111

private theorem check_100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw321 := cornerPower qLo qHi (396845/2097152:ℚ) (714591512307,714591512323) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (3797459/2097152:ℚ) (25627336888166,25627336888331) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw321,pw321,pw322,pw321]⟩

private def pw323 := cornerPower qLo qHi (15998721/33554432:ℚ) (3091531164434,3091531164461) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (778495/33554432:ℚ) (25667773652,25667773656) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (51110143/33554432:ℚ) (19483335801956,19483335802047) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw323,pw324,pw325,pw324]⟩

private def pw326 := cornerPower (2-qHi) (2-qLo) (16/29:ℚ) (7812768185249,7812768185302) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(5972969/4194304:ℚ), (9543305/8388608:ℚ), (-7992683/8388608:ℚ)]

private def mixed_1010 : ℚ := (-5401949/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 0 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt71 pt29 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw73,pw326,pw107] (by decide +kernel) (gx:=gap1Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def pw327 := cornerPower qLo qHi (1530189/2097152:ℚ) (6067959483757,6067959483781) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (566963/2097152:ℚ) (1257830508842,1257830508863) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (2664115/2097152:ℚ) (14612150990858,14612150990898) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw327,pw328,pw329,pw328]⟩

private def pw330 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def shift_1011 : Fin 3 → ℚ := ![(3026335/4194304:ℚ), (-2243231/8388608:ℚ), (-758483/4194304:ℚ)]

private def mixed_1011 : ℚ := (134221/524288:ℚ)

private def form_1011 : CornerBilinear := cornerBilinearOf 0 shift_1011 mixed_1011

private theorem check_1011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011) (cross:=mixed_1011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011) (ps:=profiles) box_1011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt72 pt70 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw33,pw330,pw49] (by decide +kernel) (gx:=gap7Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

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

private def pw331 := cornerPower qLo qHi (4754479/33554432:ℚ) (451779369592,451779369605) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (560175/33554432:ℚ) (15235130361,15235130365) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (28799953/33554432:ℚ) (7849190687730,7849190687746) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (32994257/33554432:ℚ) (9736693190882,9736693190886) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw31,pw7,![pw331,pw332,pw333,pw334]⟩

private def pw335 := cornerPower qLo qHi (1574239/8388608:ℚ) (705238094798,705238094814) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (1375/8388608:ℚ) (10006983,10006986) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (7338657/8388608:ℚ) (8090138945935,8090138945949) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (7862945/8388608:ℚ) (9025165279824,9025165279833) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw31,pw44,![pw335,pw336,pw337,pw338]⟩

private def gap31Cap : ℚ := 4*(pw44.cert.values.hi)

private theorem gap31 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_uniform pw44 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000 : Fin 3 → ℚ := ![(1747251/2097152:ℚ), (141881/2097152:ℚ), (29545/524288:ℚ)]

private def mixed_110000000 : ℚ := (-552991/131072:ℚ)

private def form_110000000 : CornerBilinear := cornerBilinearOf 0 shift_110000000 mixed_110000000

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000) (cross:=mixed_110000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000) (ps:=profiles) box_110000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt43 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw71,pw110,pw64] (by decide +kernel) (gx:=gap31Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_110000001 : RayRectangle := box_11000000.half true true

private def pw339 := cornerPower qLo qHi (494357/2097152:ℚ) (1012265927834,1012265927853) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (29931/2097152:ℚ) (11883324160,11883324163) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (1864939/2097152:ℚ) (8302749703583,8302749703596) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw31,pw31,![pw339,pw340,pw341,pw341]⟩

private def shift_110000001 : Fin 3 → ℚ := ![(14153763/16777216:ℚ), (36405/2097152:ℚ), (-116665/1048576:ℚ)]

private def mixed_110000001 : ℚ := (-447515/131072:ℚ)

private def form_110000001 : CornerBilinear := cornerBilinearOf 0 shift_110000001 mixed_110000001

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001) (cross:=mixed_110000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001) (ps:=profiles) box_110000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt53 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw99,pw64,pw35] (by decide +kernel) (gx:=gap31Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw342 := cornerPower qLo qHi (3839081/16777216:ℚ) (965702185602,965702185620) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (355223/16777216:ℚ) (22203730895,22203730899) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (12938135/16777216:ℚ) (6624297169442,6624297169464) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (17132439/16777216:ℚ) (10337655290626,10337655290631) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw342,pw343,pw344,pw345]⟩

private def pw346 := cornerPower qLo qHi (10243069/33554432:ℚ) (1524886261518,1524886261541) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (2339843/33554432:ℚ) (146855677073,146855677080) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (27505667/33554432:ℚ) (7297495161413,7297495161431) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (31699971/33554432:ℚ) (9138304992156,9138304992164) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw15,pw31,![pw346,pw347,pw348,pw349]⟩

private def shift_11000001 : Fin 3 → ℚ := ![(3736605/4194304:ℚ), (-826531/2097152:ℚ), (-1648407/2097152:ℚ)]

private def mixed_11000001 : ℚ := (295163/131072:ℚ)

private def form_11000001 : CornerBilinear := cornerBilinearOf 0 shift_11000001 mixed_11000001

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001) (cross:=mixed_11000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001) (ps:=profiles) box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw71,pw88,pw48] (by decide +kernel) (gx:=gap16Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw350 := cornerPower qLo qHi (3160683/16777216:ℚ) (709576036738,709576036754) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (14955/16777216:ℚ) (146544594,146544597) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (15713685/16777216:ℚ) (9014065915667,9014065915676) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (14665109/16777216:ℚ) (8079478864589,8079478864604) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw44,pw31,![pw350,pw351,pw352,pw353]⟩

private def pw354 := cornerPower qLo qHi (4018323/16777216:ℚ) (1038133764234,1038133764253) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (175981/16777216:ℚ) (7293843635,7293843638) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (15904621/16777216:ℚ) (9188281754411,9188281754419) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (13807469/16777216:ℚ) (7343497466627,7343497466645) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw44,pw265,![pw354,pw355,pw356,pw357]⟩

private def shift_1100001000 : Fin 3 → ℚ := ![(15039025/16777216:ℚ), (-104039/1048576:ℚ), (-8739/16384:ℚ)]

private def mixed_1100001000 : ℚ := (-6713/4096:ℚ)

private def form_1100001000 : CornerBilinear := cornerBilinearOf 0 shift_1100001000 mixed_1100001000

private theorem check_1100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000) (cross:=mixed_1100001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000) (ps:=profiles) box_1100001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt63 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw93,pw64,pw78] (by decide +kernel) (gx:=gap14Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def box_11000010010 : RayRectangle := box_1100001001.half false false

private def pw358 := cornerPower qLo qHi (7284059/33554432:ℚ) (888327739578,888327739595) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (55973/33554432:ℚ) (395673205,395673208) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (32561829/33554432:ℚ) (9535211816785,9535211816791) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (27318949/33554432:ℚ) (7219135443012,7219135443031) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw153,pw265,![pw358,pw359,pw360,pw361]⟩

private def pw362 := cornerPower qLo qHi (8853957/33554432:ℚ) (1210377694778,1210377694799) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (583227/33554432:ℚ) (16240711313,16240711317) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (33089083/33554432:ℚ) (9781083106868,9781083106872) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (25749051/33554432:ℚ) (6572752503892,6572752503914) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw153,pw15,![pw362,pw363,pw364,pw365]⟩

private def shift_11000010010 : Fin 3 → ℚ := ![(15924235/16777216:ℚ), (-149637/65536:ℚ), (-427183/524288:ℚ)]

private def mixed_11000010010 : ℚ := (83261/8192:ℚ)

private def form_11000010010 : CornerBilinear := cornerBilinearOf 0 shift_11000010010 mixed_11000010010

private theorem check_11000010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010010) (cross:=mixed_11000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010010) (ps:=profiles) box_11000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt66 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw33,pw93,pw64,pw79] (by decide +kernel) (gx:=gap17Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_11000010011 : RayRectangle := box_1100001001.half false true

private def pw366 := cornerPower qLo qHi (590657/2097152:ℚ) (1342158382199,1342158382220) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (64703/2097152:ℚ) (40326306478,40326306483) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (2030783/2097152:ℚ) (9503067104634,9503067104640) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (1637567/2097152:ℚ) (6756568146240,6756568146261) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw44,pw15,![pw366,pw367,pw368,pw369]⟩

private def shift_11000010011 : Fin 3 → ℚ := ![(7711767/8388608:ℚ), (-696395/524288:ℚ), (-338677/524288:ℚ)]

private def mixed_11000010011 : ℚ := (1219/256:ℚ)

private def form_11000010011 : CornerBilinear := cornerBilinearOf 0 shift_11000010011 mixed_11000010011

private theorem check_11000010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010011) (cross:=mixed_11000010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010011) (ps:=profiles) box_11000010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt82 pt80 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw93,pw64,pw79] (by decide +kernel) (gx:=gap18Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_1100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001001 :=
  adaptiveCornerCheck_split box_1100001001 false check_11000010010 check_11000010011

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw370 := cornerPower qLo qHi (10571975/33554432:ℚ) (1603218417262,1603218417285) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (2010937/33554432:ℚ) (115509798441,115509798447) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (31371065/33554432:ℚ) (8988482946001,8988482946011) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (27176761/33554432:ℚ) (7159673234329,7159673234348) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw31,pw15,![pw370,pw371,pw372,pw373]⟩

private def shift_110000101 : Fin 3 → ℚ := ![(15640225/16777216:ℚ), (-1006653/1048576:ℚ), (-1498877/2097152:ℚ)]

private def mixed_110000101 : ℚ := (466883/131072:ℚ)

private def form_110000101 : CornerBilinear := cornerBilinearOf 0 shift_110000101 mixed_110000101

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000101) (cross:=mixed_110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000101) (ps:=profiles) box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt83 pt76 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw99,pw110,pw88] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw374 := cornerPower qLo qHi (3138767/8388608:ℚ) (2105380790829,2105380790855) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (1055537/8388608:ℚ) (374274898936,374274898947) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (7346993/8388608:ℚ) (8104708971957,8104708971971) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw374,pw375,pw376,pw376]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(3553347/4194304:ℚ), (-586469/2097152:ℚ), (-915375/2097152:ℚ)]

private def mixed_11000011 : ℚ := (43783/32768:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 0 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt84 pt78 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw63,pw35,pw110] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw377 := cornerPower qLo qHi (1004279/2097152:ℚ) (3112918713749,3112918713777) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (568585/2097152:ℚ) (1263538724167,1263538724187) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (1617161/2097152:ℚ) (6623609844326,6623609844347) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (2141449/2097152:ℚ) (10336845264597,10336845264602) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw377,pw378,pw379,pw380]⟩

private def shift_110001 : Fin 3 → ℚ := ![(13055529/16777216:ℚ), (237829/4194304:ℚ), (-1125681/4194304:ℚ)]

private def mixed_110001 : ℚ := (443079/1048576:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 0 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt85 pt24 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw33,pw88,pw315] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def box_1100100000 : RayRectangle := box_110010000.half false false

private def pw381 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (5906521/16777216:ℚ) (1911598998009,1911598998034) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (384935/16777216:ℚ) (25218512658,25218512662) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (17162151/16777216:ℚ) (10366085097645,10366085097650) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (10870695/16777216:ℚ) (5026826199073,5026826199099) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw7,pw381,![pw382,pw383,pw384,pw385]⟩

private def pw386 := cornerPower qLo qHi (3109063/8388608:ℚ) (2073888796658,2073888796683) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (298809/8388608:ℚ) (50641293675,50641293680) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (8425273/8388608:ℚ) (10069364184450,10069364184453) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (5541689/8388608:ℚ) (5183595052437,5183595052463) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw153,pw381,![pw386,pw387,pw388,pw389]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw32.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100100000 : Fin 3 → ℚ := ![(15009053/16777216:ℚ), (150771/131072:ℚ), (-1251141/2097152:ℚ)]

private def mixed_1100100000 : ℚ := (-117001/32768:ℚ)

private def form_1100100000 : CornerBilinear := cornerBilinearOf 0 shift_1100100000 mixed_1100100000

private theorem check_1100100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100000) (cross:=mixed_1100100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100000) (ps:=profiles) box_1100100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt87 pt82 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw99,pw48,pw19] (by decide +kernel) (gx:=gap17Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1100100001 : RayRectangle := box_110010000.half false true

private def pw390 := cornerPower qLo qHi (6358511/16777216:ℚ) (2148587859808,2148587859834) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (981521/16777216:ℚ) (111179842468,111179842475) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (16710161/16777216:ℚ) (9936726479374,9936726479378) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (11467281/16777216:ℚ) (5471041170425,5471041170450) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw44,pw381,![pw390,pw391,pw392,pw393]⟩

private def shift_1100100001 : Fin 3 → ℚ := ![(8157987/8388608:ℚ), (-703837/524288:ℚ), (-56279/65536:ℚ)]

private def mixed_1100100001 : ℚ := (315785/65536:ℚ)

private def form_1100100001 : CornerBilinear := cornerBilinearOf 0 shift_1100100001 mixed_1100100001

private theorem check_1100100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100001) (cross:=mixed_1100100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100001) (ps:=profiles) box_1100100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt88 pt83 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw167,pw99,pw48,pw19] (by decide +kernel) (gx:=gap18Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_110010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010000 :=
  adaptiveCornerCheck_split box_110010000 false check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw394 := cornerPower qLo qHi (13082293/33554432:ℚ) (2247220552095,2247220552121) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (3694923/33554432:ℚ) (302954144727,302954144737) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (33055051/33554432:ℚ) (9765143485516,9765143485521) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (24666443/33554432:ℚ) (6140168348974,6140168348997) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw31,pw381,![pw394,pw395,pw396,pw397]⟩

private def shift_110010001 : Fin 3 → ℚ := ![(16493571/16777216:ℚ), (-1585271/1048576:ℚ), (-962775/1048576:ℚ)]

private def mixed_110010001 : ℚ := (23631/4096:ℚ)

private def form_110010001 : CornerBilinear := cornerBilinearOf 0 shift_110010001 mixed_110010001

private theorem check_110010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010001) (cross:=mixed_110010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010001) (ps:=profiles) box_110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt89 pt84 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw167,pw45,pw64,pw72] (by decide +kernel) (gx:=gap15Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_11001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def pw398 := cornerPower qLo qHi (7822935/16777216:ℚ) (2984162024044,2984162024071) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (1614249/16777216:ℚ) (244619106812,244619106821) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (17342889/16777216:ℚ) (10539643333536,10539643333543) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (10002857/16777216:ℚ) (4405792330275,4405792330302) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw44,pw3,![pw398,pw399,pw400,pw401]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw107.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010010 : Fin 3 → ℚ := ![(6628699/8388608:ℚ), (159479/262144:ℚ), (-83407/262144:ℚ)]

private def mixed_110010010 : ℚ := (-20555/16384:ℚ)

private def form_110010010 : CornerBilinear := cornerBilinearOf 0 shift_110010010 mixed_110010010

private theorem check_110010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010010) (cross:=mixed_110010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010010) (ps:=profiles) box_110010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt70 pt89 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw45,pw47,pw87] (by decide +kernel) (gx:=gap14Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw402 := cornerPower qLo qHi (8326029/16777216:ℚ) (3294006693009,3294006693037) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (2159731/16777216:ℚ) (388039392172,388039392184) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (16839795/16777216:ℚ) (10059183549474,10059183549478) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (10548339/16777216:ℚ) (4792623213519,4792623213546) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw31,pw3,![pw402,pw403,pw404,pw405]⟩

private def shift_110010011 : Fin 3 → ℚ := ![(5644629/8388608:ℚ), (325757/131072:ℚ), (-190779/2097152:ℚ)]

private def mixed_110010011 : ℚ := (-640917/131072:ℚ)

private def form_110010011 : CornerBilinear := cornerBilinearOf 0 shift_110010011 mixed_110010011

private theorem check_110010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010011) (cross:=mixed_110010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010011) (ps:=profiles) box_110010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt91 pt90 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw63,pw65,pw62] (by decide +kernel) (gx:=gap15Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_11001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw406 := cornerPower qLo qHi (7427925/16777216:ℚ) (2748889215837,2748889215864) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (3057835/16777216:ℚ) (673329982295,673329982310) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (15640747/16777216:ℚ) (8947840430682,8947840430692) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (13543595/16777216:ℚ) (7122308415847,7122308415866) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw15,pw381,![pw406,pw407,pw408,pw409]⟩

private def shift_11001010 : Fin 3 → ℚ := ![(6814021/8388608:ℚ), (-305013/2097152:ℚ), (-311351/1048576:ℚ)]

private def mixed_11001010 : ℚ := (1637/2048:ℚ)

private def form_11001010 : CornerBilinear := cornerBilinearOf 0 shift_11001010 mixed_11001010

private theorem check_11001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001010) (cross:=mixed_11001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001010) (ps:=profiles) box_11001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt90 pt85 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw46,pw64,pw88] (by decide +kernel) (gx:=gap16Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def box_110010110 : RayRectangle := box_11001011.half false false

private def pw410 := cornerPower qLo qHi (13951865/33554432:ℚ) (2488529847110,2488529847136) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (4922503/33554432:ℚ) (477345104787,477345104800) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (32185479/33554432:ℚ) (9361127567074,9361127567081) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (25894023/33554432:ℚ) (6631501871196,6631501871217) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw265,pw381,![pw410,pw411,pw412,pw413]⟩

private def pw414 := cornerPower qLo qHi (1052509/2097152:ℚ) (3353171324844,3353171324872) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (389283/2097152:ℚ) (693130069583,693130069599) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (2093219/2097152:ℚ) (9970291913294,9970291913297) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (1437859/2097152:ℚ) (5497979000167,5497979000192) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw265,pw3,![pw414,pw415,pw416,pw417]⟩

private def shift_110010110 : Fin 3 → ℚ := ![(10116139/8388608:ℚ), (-932727/524288:ℚ), (-2835585/2097152:ℚ)]

private def mixed_110010110 : ℚ := (340743/65536:ℚ)

private def form_110010110 : CornerBilinear := cornerBilinearOf 0 shift_110010110 mixed_110010110

private theorem check_110010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010110) (cross:=mixed_110010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010110) (ps:=profiles) box_110010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt92 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw46,pw48,pw19] (by decide +kernel) (gx:=gap29Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_110010111 : RayRectangle := box_11001011.half false true

private def pw418 := cornerPower qLo qHi (17180887/33554432:ℚ) (3461342458097,3461342458125) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (7984937/33554432:ℚ) (1027566931759,1027566931778) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (33150761/33554432:ℚ) (9809995772692,9809995772696) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (24762153/33554432:ℚ) (6177972752210,6177972752233) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw418,pw419,pw420,pw421]⟩

private def shift_110010111 : Fin 3 → ℚ := ![(19271321/16777216:ℚ), (-1545135/1048576:ℚ), (-2480853/2097152:ℚ)]

private def mixed_110010111 : ℚ := (281621/65536:ℚ)

private def form_110010111 : CornerBilinear := cornerBilinearOf 0 shift_110010111 mixed_110010111

private theorem check_110010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010111) (cross:=mixed_110010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010111) (ps:=profiles) box_110010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt95 pt93 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw32,pw64,pw72] (by decide +kernel) (gx:=gap30Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_11001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_split box_11001011 false check_110010110 check_110010111

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw422 := cornerPower qLo qHi (4562173/8388608:ℚ) (3808453443703,3808453443731) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (2777859/8388608:ℚ) (1734803023962,1734803023985) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (6972163/8388608:ℚ) (7459196670500,7459196670517) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (8020739/8388608:ℚ) (9313910011490,9313910011498) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw3,pw381,![pw422,pw423,pw424,pw425]⟩

private def pw426 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_1100110 : Fin 3 → ℚ := ![(1572277/2097152:ℚ), (54975/524288:ℚ), (-40523/262144:ℚ)]

private def mixed_1100110 : ℚ := (60277/262144:ℚ)

private def form_1100110 : CornerBilinear := cornerBilinearOf 0 shift_1100110 mixed_1100110

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110) (cross:=mixed_1100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110) (ps:=profiles) box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt93 pt86 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw426,pw66,pw35,pw48] (by decide +kernel) (gx:=gap13Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1100111 : RayRectangle := box_110011.half true true

private def pw427 := cornerPower qLo qHi (20413603/33554432:ℚ) (4549013057441,4549013057468) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (13140829/33554432:ℚ) (2263178296143,2263178296168) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (29918045/33554432:ℚ) (8337626370959,8337626370972) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw427,pw428,pw429,pw429]⟩

private def shift_1100111 : Fin 3 → ℚ := ![(12769697/16777216:ℚ), (80271/1048576:ℚ), (-388011/2097152:ℚ)]

private def mixed_1100111 : ℚ := (80063/262144:ℚ)

private def form_1100111 : CornerBilinear := cornerBilinearOf 0 shift_1100111 mixed_1100111

private theorem check_1100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100111) (cross:=mixed_1100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100111) (ps:=profiles) box_1100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt96 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw167,pw64,pw110] (by decide +kernel) (gx:=gap13Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw430 := cornerPower qLo qHi (5491901/8388608:ℚ) (5109976300143,5109976300169) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (4993859/8388608:ℚ) (4395228441625,4395228441653) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (11285315/8388608:ℚ) (16002243301290,16002243301344) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw430,pw431,pw431,pw432]⟩

private def shift_11010 : Fin 3 → ℚ := ![(87517/131072:ℚ), (2329011/8388608:ℚ), (-99995/1048576:ℚ)]

private def mixed_11010 : ℚ := (160457/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt86 pt25 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw94,pw19,pw144] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw433 := cornerPower qLo qHi (13112623/16777216:ℚ) (6766451214048,6766451214069) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (12053201/16777216:ℚ) (5920680869627,5920680869650) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (20441809/16777216:ℚ) (13676938037750,13676938037782) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw433,pw434,pw434,pw435]⟩

private def shift_11011 : Fin 3 → ℚ := ![(690033/1048576:ℚ), (2401971/8388608:ℚ), (-59583/1048576:ℚ)]

private def mixed_11011 : ℚ := (87497/2097152:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 0 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt98 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw163,pw88,pw306] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw436 := cornerPower qLo qHi (19654737/33554432:ℚ) (4283913595501,4283913595529) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (5511087/33554432:ℚ) (570922171130,570922171144) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (39065519/33554432:ℚ) (12725556946901,12725556946925) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (13899695/33554432:ℚ) (2473797398478,2473797398504) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw7,pw53,![pw436,pw437,pw438,pw439]⟩

private def pw440 := cornerPower qLo qHi (21518949/33554432:ℚ) (4945554939054,4945554939081) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (7841179/33554432:ℚ) (998399985808,998399985827) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (37201307/33554432:ℚ) (11776588112751,11776588112767) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (16229787/33554432:ℚ) (3162598571654,3162598571681) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw31,pw53,![pw440,pw441,pw442,pw443]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110000 : Fin 3 → ℚ := ![(3088585/4194304:ℚ), (-49781/262144:ℚ), (-882983/4194304:ℚ)]

private def mixed_1110000 : ℚ := (52599/131072:ℚ)

private def form_1110000 : CornerBilinear := cornerBilinearOf 0 shift_1110000 mixed_1110000

private theorem check_1110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000) (cross:=mixed_1110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000) (ps:=profiles) box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt101 pt92 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw32,pw20,pw36] (by decide +kernel) (gx:=gap31Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def pw444 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (9554661/16777216:ℚ) (4097032009399,4097032009427) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (3028251/16777216:ℚ) (663034244596,663034244611) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (17708315/16777216:ℚ) (10893790239964,10893790239974) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (9319707/16777216:ℚ) (3938502445879,3938502445907) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw31,pw444,![pw445,pw446,pw447,pw448]⟩

private def pw449 := cornerPower qLo qHi (10457985/16777216:ℚ) (4727720197340,4727720197366) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (4222079/16777216:ℚ) (1122795613456,1122795613475) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (16804991/16777216:ℚ) (10026252057882,10026252057885) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (10513535/16777216:ℚ) (4767584163001,4767584163028) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw15,pw444,![pw449,pw450,pw451,pw452]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11100010 : Fin 3 → ℚ := ![(5371767/16777216:ℚ), (6679599/2097152:ℚ), (917707/2097152:ℚ)]

private def mixed_11100010 : ℚ := (-1277819/262144:ℚ)

private def form_11100010 : CornerBilinear := cornerBilinearOf 0 shift_11100010 mixed_11100010

private theorem check_11100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100010) (cross:=mixed_11100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100010) (ps:=profiles) box_11100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt103 pt96 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw33,pw65,pw62] (by decide +kernel) (gx:=gap16Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw453 := cornerPower qLo qHi (11637103/16777216:ℚ) (5600013251718,5600013251743) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (5140113/16777216:ℚ) (1533662881447,1533662881469) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (17723025/16777216:ℚ) (10908136507488,10908136507498) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (9334417/16777216:ℚ) (3948359812852,3948359812880) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw15,pw53,![pw453,pw454,pw455,pw456]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw94.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11100011 : Fin 3 → ℚ := ![(736227/1048576:ℚ), (33549/2097152:ℚ), (-181933/1048576:ℚ)]

private def mixed_11100011 : ℚ := (51391/262144:ℚ)

private def form_11100011 : CornerBilinear := cornerBilinearOf 0 shift_11100011 mixed_11100011

private theorem check_11100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100011) (cross:=mixed_11100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100011) (ps:=profiles) box_11100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt102 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw163,pw116,pw162,pw36] (by decide +kernel) (gx:=gap16Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_1110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def pw457 := cornerPower qLo qHi (27933617/33554432:ℚ) (7478267203444,7478267203461) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (14009423/33554432:ℚ) (2504821257742,2504821257768) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (39175247/33554432:ℚ) (12782256045572,12782256045596) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw457,pw458,pw459,pw458]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw62.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111001 : Fin 3 → ℚ := ![(2901835/4194304:ℚ), (68207/4194304:ℚ), (-633983/4194304:ℚ)]

private def mixed_111001 : ℚ := (42219/262144:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 0 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt73 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw320,pw137,pw426] (by decide +kernel) (gx:=gap12Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def box_11101000 : RayRectangle := box_1110100.half false false

private def box_111010000 : RayRectangle := box_11101000.half true false

private def pw460 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (18904893/33554432:ℚ) (4027781568375,4027781568403) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (8358083/33554432:ℚ) (1104709643450,1104709643470) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (33523907/33554432:ℚ) (9985585181189,9985585181193) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (23038147/33554432:ℚ) (5510257628202,5510257628227) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw15,pw460,![pw461,pw462,pw463,pw464]⟩

private def pw465 := cornerPower qLo qHi (146681/262144:ℚ) (3984063494341,3984063494369) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (82695/262144:ℚ) (1606340565163,1606340565186) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (246535/262144:ℚ) (9072830110599,9072830110608) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (213767/262144:ℚ) (7237248685003,7237248685022) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw381,pw3,![pw465,pw466,pw467,pw468]⟩

private def pw469 := cornerPower qLo qHi (2491561/4194304:ℚ) (4380260094397,4380260094424) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (1440599/4194304:ℚ) (1838197973408,1838197973432) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (4062039/4194304:ℚ) (9504821248486,9504821248492) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (3275607/4194304:ℚ) (6758114808770,6758114808791) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw381,pw460,![pw469,pw470,pw471,pw472]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010000 : Fin 3 → ℚ := ![(25643915/16777216:ℚ), (-4030617/2097152:ℚ), (-904401/524288:ℚ)]

private def mixed_111010000 : ℚ := (283343/65536:ℚ)

private def form_111010000 : CornerBilinear := cornerBilinearOf 0 shift_111010000 mixed_111010000

private theorem check_111010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010000) (cross:=mixed_111010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010000) (ps:=profiles) box_111010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw66,pw64,pw79] (by decide +kernel) (gx:=gap32Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_111010001 : RayRectangle := box_11101000.half true true

private def pw473 := cornerPower qLo qHi (10512257/16777216:ℚ) (4766665652750,4766665652776) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (6264959/16777216:ℚ) (2098700213839,2098700213865) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (16750719/16777216:ℚ) (9974979551051,9974979551054) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (12556415/16777216:ℚ) (6317216443656,6317216443679) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw381,pw444,![pw473,pw474,pw475,pw476]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw426.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw426 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010001 : Fin 3 → ℚ := ![(8642531/4194304:ℚ), (-3600951/1048576:ℚ), (-2800603/1048576:ℚ)]

private def mixed_111010001 : ℚ := (919051/131072:ℚ)

private def form_111010001 : CornerBilinear := cornerBilinearOf 0 shift_111010001 mixed_111010001

private theorem check_111010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010001) (cross:=mixed_111010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010001) (ps:=profiles) box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt104 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw107,pw48,pw19] (by decide +kernel) (gx:=gap32Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_11101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101000 :=
  adaptiveCornerCheck_split box_11101000 true check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half false true

private def pw477 := cornerPower qLo qHi (5631839/8388608:ℚ) (5317880978079,5317880978105) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (3805345/8388608:ℚ) (2856859812509,2856859812536) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (7999649/8388608:ℚ) (9275123655806,9275123655813) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (6951073/8388608:ℚ) (7423466463177,7423466463195) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw3,pw444,![pw477,pw478,pw479,pw480]⟩

private def shift_11101001 : Fin 3 → ℚ := ![(13541853/16777216:ℚ), (-83655/2097152:ℚ), (-558973/2097152:ℚ)]

private def mixed_11101001 : ℚ := (135593/262144:ℚ)

private def form_11101001 : CornerBilinear := cornerBilinearOf 0 shift_11101001 mixed_11101001

private theorem check_11101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101001) (cross:=mixed_11101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101001) (ps:=profiles) box_11101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt110 pt98 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw87,pw17,pw64,pw88] (by decide +kernel) (gx:=gap33Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_1110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_split box_1110100 false check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def pw481 := cornerPower qLo qHi (6236299/8388608:ℚ) (6250510938610,6250510938633) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (3200885/8388608:ℚ) (2171802163831,2171802163856) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (8443765/8388608:ℚ) (10104415115786,10104415115789) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (5298037/8388608:ℚ) (4827043875010,4827043875037) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw381,pw53,![pw481,pw482,pw483,pw484]⟩

private def shift_11101010 : Fin 3 → ℚ := ![(-3877473/8388608:ℚ), (4900419/1048576:ℚ), (44747/32768:ℚ)]

private def mixed_11101010 : ℚ := (-781223/131072:ℚ)

private def form_11101010 : CornerBilinear := cornerBilinearOf 0 shift_11101010 mixed_11101010

private theorem check_11101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101010) (cross:=mixed_11101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101010) (ps:=profiles) box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt105 pt110 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw167,pw65,pw62] (by decide +kernel) (gx:=gap32Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_11101011 : RayRectangle := box_1110101.half false true

private def box_111010110 : RayRectangle := box_11101011.half true false

private def pw485 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (11519065/16777216:ℚ) (5510251183658,5510251183683) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (6306727/16777216:ℚ) (2120920011281,2120920011306) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (16792487/16777216:ℚ) (10014430526010,10014430526013) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (11549607/16777216:ℚ) (5533425512790,5533425512815) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw381,pw485,![pw486,pw487,pw488,pw489]⟩

private def pw490 := cornerPower qLo qHi (23656895/33554432:ℚ) (5746655136975,5746655136999) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (16188993/33554432:ℚ) (3150008533997,3150008534025) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (32966209/33554432:ℚ) (9723577655724,9723577655729) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (26674753/33554432:ℚ) (6951192300840,6951192300860) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw3,pw485,![pw490,pw491,pw492,pw493]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw94.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010110 : Fin 3 → ℚ := ![(23459849/8388608:ℚ), (-2061615/524288:ℚ), (-3617271/1048576:ℚ)]

private def mixed_111010110 : ℚ := (884077/131072:ℚ)

private def form_111010110 : CornerBilinear := cornerBilinearOf 0 shift_111010110 mixed_111010110

private theorem check_111010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010110) (cross:=mixed_111010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010110) (ps:=profiles) box_111010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt113 pt111 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw163,pw16,pw48,pw79] (by decide +kernel) (gx:=gap33Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_111010111 : RayRectangle := box_11101011.half true true

private def pw494 := cornerPower qLo qHi (25132409/33554432:ℚ) (6325024422155,6325024422178) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (16810631/33554432:ℚ) (3343861970349,3343861970377) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (33587847/33554432:ℚ) (10015788360153,10015788360156) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (25199239/33554432:ℚ) (6351702593298,6351702593321) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw3,pw53,![pw494,pw495,pw496,pw497]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw87.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010111 : Fin 3 → ℚ := ![(30814323/16777216:ℚ), (-3268685/2097152:ℚ), (-1076573/524288:ℚ)]

private def mixed_111010111 : ℚ := (6743/2048:ℚ)

private def form_111010111 : CornerBilinear := cornerBilinearOf 0 shift_111010111 mixed_111010111

private theorem check_111010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010111) (cross:=mixed_111010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010111) (ps:=profiles) box_111010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt112 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw73,pw48,pw72] (by decide +kernel) (gx:=gap33Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_11101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_split box_11101011 true check_111010110 check_111010111

private theorem check_1110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def pw498 := cornerPower qLo qHi (29558177/33554432:ℚ) (8179232529099,8179232529113) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (16579167/33554432:ℚ) (3271182640853,3271182640881) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (37550687/33554432:ℚ) (11952367559534,11952367559551) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw381,pw0,![pw498,pw499,pw500,pw499]⟩

private def shift_1110110 : Fin 3 → ℚ := ![(11101803/16777216:ℚ), (35859/262144:ℚ), (-557967/4194304:ℚ)]

private def mixed_1110110 : ℚ := (23215/262144:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 0 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt106 pt112 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw16,pw20,pw36] (by decide +kernel) (gx:=gap32Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half false true

private def pw501 := cornerPower qLo qHi (15564485/16777216:ℚ) (8878789789610,8878789789621) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (9601339/16777216:ℚ) (4128801115708,4128801115736) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (17989947/16777216:ℚ) (11169666191054,11169666191065) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw501,pw502,pw503,pw502]⟩

private def shift_1110111 : Fin 3 → ℚ := ![(-3109809/8388608:ℚ), (6060679/2097152:ℚ), (3732063/4194304:ℚ)]

private def mixed_1110111 : ℚ := (-345895/131072:ℚ)

private def form_1110111 : CornerBilinear := cornerBilinearOf 0 shift_1110111 mixed_1110111

private theorem check_1110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111) (cross:=mixed_1110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111) (ps:=profiles) box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt116 pt115 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw49,pw162,pw19] (by decide +kernel) (gx:=gap33Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 false check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw504 := cornerPower qLo qHi (23411013/33554432:ℚ) (5652275356171,5652275356196) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (18532027/33554432:ℚ) (3902598965666,3902598965694) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (26920635/33554432:ℚ) (7053021525077,7053021525097) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (35309243/33554432:ℚ) (10841483579199,10841483579208) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw53,pw3,![pw504,pw505,pw506,pw507]⟩

private def pw508 := cornerPower qLo qHi (25540199/33554432:ℚ) (6488455720127,6488455720149) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (20597145/33554432:ℚ) (4614009732859,4614009732886) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (28985753/33554432:ℚ) (7929601745970,7929601745985) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (33180057/33554432:ℚ) (9823739826947,9823739826951) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw53,pw444,![pw508,pw509,pw510,pw511]⟩

private def shift_1111000 : Fin 3 → ℚ := ![(10689981/16777216:ℚ), (629313/2097152:ℚ), (14265/2097152:ℚ)]

private def mixed_1111000 : ℚ := (-15433/524288:ℚ)

private def form_1111000 : CornerBilinear := cornerBilinearOf 0 shift_1111000 mixed_1111000

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111000) (cross:=mixed_1111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111000) (ps:=profiles) box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt111 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw94,pw110,pw65] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def pw512 := cornerPower qLo qHi (24076677/33554432:ℚ) (5909113797885,5909113797909) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (17866363/33554432:ℚ) (3682764848522,3682764848550) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (30449275/33554432:ℚ) (8573486716822,8573486716834) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw444,pw444,![pw512,pw513,pw514,pw514]⟩

private def pw515 := cornerPower qLo qHi (13110221/16777216:ℚ) (6764486768004,6764486768025) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (9958451/16777216:ℚ) (4374832683468,4374832683495) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (16249907/16777216:ℚ) (9506444772436,9506444772442) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (14152755/16777216:ℚ) (7636681926634,7636681926651) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw444,pw53,![pw515,pw516,pw517,pw518]⟩

private def shift_11110010 : Fin 3 → ℚ := ![(22698169/16777216:ℚ), (-1758609/2097152:ℚ), (-2353053/2097152:ℚ)]

private def mixed_11110010 : ℚ := (57661/32768:ℚ)

private def form_11110010 : CornerBilinear := cornerBilinearOf 0 shift_11110010 mixed_11110010

private theorem check_11110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110010) (cross:=mixed_11110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110010) (ps:=profiles) box_11110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt115 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw49,pw48,pw35] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw519 := cornerPower qLo qHi (27664781/33554432:ℚ) (7364516425111,7364516425129) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (22666867/33554432:ℚ) (5370173682076,5370173682102) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (31055475/33554432:ℚ) (8845587677794,8845587677805) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw53,pw53,![pw519,pw520,pw521,pw521]⟩

private def shift_11110011 : Fin 3 → ℚ := ![(11216549/16777216:ℚ), (537715/2097152:ℚ), (-2227/32768:ℚ)]

private def mixed_11110011 : ℚ := (19183/262144:ℚ)

private def form_11110011 : CornerBilinear := cornerBilinearOf 0 shift_11110011 mixed_11110011

private theorem check_11110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110011) (cross:=mixed_11110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110011) (ps:=profiles) box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt121 pt119 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw87,pw110,pw64] (by decide +kernel) (gx:=gap36Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw522 := cornerPower qLo qHi (30469431/33554432:ℚ) (8582483514032,8582483514044) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (28250825/33554432:ℚ) (7613311029272,7613311029289) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (36639433/33554432:ℚ) (11495920428548,11495920428562) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw0,pw53,![pw522,pw523,pw523,pw524]⟩

private def shift_111101 : Fin 3 → ℚ := ![(648371/1048576:ℚ), (1360905/4194304:ℚ), (-88213/4194304:ℚ)]

private def mixed_111101 : ℚ := (9583/1048576:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 0 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt122 pt100 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw35,pw79,pw35,pw168] (by decide +kernel) (gx:=gap37Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw525 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (14420951/16777216:ℚ) (7867319053090,7867319053106) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (8647721/16777216:ℚ) (3497992743687,3497992743714) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (17036329/16777216:ℚ) (10245890367747,10245890367751) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (10744873/16777216:ℚ) (4934921641010,4934921641036) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw3,pw525,![pw526,pw527,pw528,pw529]⟩

private def pw530 := cornerPower qLo qHi (29272809/33554432:ℚ) (8054428256827,8054428256841) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (21058839/33554432:ℚ) (4779005947870,4779005947896) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (33641751/33554432:ℚ) (10041277003467,10041277003471) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (25253143/33554432:ℚ) (6373250955436,6373250955459) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw444,pw525,![pw530,pw531,pw532,pw533]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw62.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111000 : Fin 3 → ℚ := ![(34024921/16777216:ℚ), (-2933637/2097152:ℚ), (-4240845/2097152:ℚ)]

private def mixed_11111000 : ℚ := (328563/131072:ℚ)

private def form_11111000 : CornerBilinear := cornerBilinearOf 0 shift_11111000 mixed_11111000

private theorem check_11111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111000) (cross:=mixed_11111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111000) (ps:=profiles) box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt124 pt121 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw36,pw48,pw79] (by decide +kernel) (gx:=gap35Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def box_111110010 : RayRectangle := box_11111001.half true false

private def pw534 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (13645235/16777216:ℚ) (7207211154549,7207211154568) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (10472013/16777216:ℚ) (4737775353488,4737775353515) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (16763469/16777216:ℚ) (9987016166928,9987016166932) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (13617741/16777216:ℚ) (7184208017926,7184208017945) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw444,pw534,![pw535,pw536,pw537,pw538]⟩

private def pw539 := cornerPower qLo qHi (28705561/33554432:ℚ) (7808455420173,7808455420189) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (23723239/33554432:ℚ) (5772219441342,5772219441366) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (32111847/33554432:ℚ) (9327207008889,9327207008896) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (30014695/33554432:ℚ) (8380357074001,8380357074014) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw53,pw534,![pw539,pw540,pw541,pw542]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw62.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110010 : Fin 3 → ℚ := ![(12373685/16777216:ℚ), (301837/2097152:ℚ), (-41923/262144:ℚ)]

private def mixed_111110010 : ℚ := (457/2048:ℚ)

private def form_111110010 : CornerBilinear := cornerBilinearOf 0 shift_111110010 mixed_111110010

private theorem check_111110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110010) (cross:=mixed_111110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110010) (ps:=profiles) box_111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt126 pt122 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw163,pw64,pw35] (by decide +kernel) (gx:=gap36Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_111110011 : RayRectangle := box_11111001.half true true

private def pw543 := cornerPower qLo qHi (29797801/33554432:ℚ) (8284576965599,8284576965612) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (24728151/33554432:ℚ) (6164532526835,6164532526858) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (33116759/33554432:ℚ) (9794052831297,9794052831301) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (28922455/33554432:ℚ) (7902173489112,7902173489128) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw53,pw525,![pw543,pw544,pw545,pw546]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw72.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw72 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110011 : Fin 3 → ℚ := ![(80189043/16777216:ℚ), (-5444613/1048576:ℚ), (-2692129/524288:ℚ)]

private def mixed_111110011 : ℚ := (890099/131072:ℚ)

private def form_111110011 : CornerBilinear := cornerBilinearOf 0 shift_111110011 mixed_111110011

private theorem check_111110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110011) (cross:=mixed_111110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110011) (ps:=profiles) box_111110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt125 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw62,pw48,pw88] (by decide +kernel) (gx:=gap36Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_11111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111001 :=
  adaptiveCornerCheck_split box_11111001 true check_111110010 check_111110011

private theorem check_1111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw547 := cornerPower qLo qHi (8163187/8388608:ℚ) (9577444588722,9577444588728) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (5468301/8388608:ℚ) (5075216228414,5075216228441) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (8614029/8388608:ℚ) (10429250730871,10429250730877) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw444,pw0,![pw547,pw548,pw549,pw548]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw78.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111010 : Fin 3 → ℚ := ![(-12465985/8388608:ℚ), (4658171/1048576:ℚ), (65337/32768:ℚ)]

private def mixed_11111010 : ℚ := (-1092871/262144:ℚ)

private def form_11111010 : CornerBilinear := cornerBilinearOf 0 shift_11111010 mixed_11111010

private theorem check_11111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111010) (cross:=mixed_11111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111010) (ps:=profiles) box_11111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt117 pt125 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw36,pw47,pw19] (by decide +kernel) (gx:=gap35Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def pw550 := cornerPower qLo qHi (33414555/33554432:ℚ) (9934008915702,9934008915706) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (25305701/33554432:ℚ) (6394287171048,6394287171070) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (33694309/33554432:ℚ) (10066152200870,10066152200873) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw53,pw0,![pw550,pw551,pw552,pw551]⟩

private def shift_11111011 : Fin 3 → ℚ := ![(5500415/16777216:ℚ), (3229865/2097152:ℚ), (-12339/262144:ℚ)]

private def mixed_11111011 : ℚ := (-236815/262144:ℚ)

private def form_11111011 : CornerBilinear := cornerBilinearOf 0 shift_11111011 mixed_11111011

private theorem check_11111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111011) (cross:=mixed_11111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111011) (ps:=profiles) box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt129 pt128 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw19,pw48,pw78] (by decide +kernel) (gx:=gap36Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_1111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw553 := cornerPower qLo qHi (32586885/33554432:ℚ) (9546843699302,9546843699308) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (30327675/33554432:ℚ) (8519283477472,8519283477484) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (34521979/33554432:ℚ) (10460865496070,10460865496077) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw0,pw525,![pw553,pw554,pw554,pw555]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(10604693/16777216:ℚ), (648129/2097152:ℚ), (-41283/1048576:ℚ)]

private def mixed_1111110 : ℚ := (7783/262144:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 0 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt128 pt123 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw88,pw64,pw47] (by decide +kernel) (gx:=gap37Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw556 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (31375325/33554432:ℚ) (8990417598529,8990417598538) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (25247779/33554432:ℚ) (6371105466102,6371105466124) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (33636387/33554432:ℚ) (10038739551311,10038739551314) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (27344931/33554432:ℚ) (7230020571168,7230020571187) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw53,pw556,![pw557,pw558,pw559,pw560]⟩

private def pw561 := cornerPower qLo qHi (3900205/4194304:ℚ) (8911664316447,8911664316457) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (3439827/4194304:ℚ) (7302941023621,7302941023640) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (3964115/4194304:ℚ) (9144222159982,9144222159991) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw525,pw525,![pw561,pw562,pw563,pw563]⟩

private def pw564 := cornerPower qLo qHi (2016609/2097152:ℚ) (9398155539950,9398155539957) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (1784479/2097152:ℚ) (7742208422377,7742208422394) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (2046623/2097152:ℚ) (9620817676771,9620817676777) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (1915551/2097152:ℚ) (8662706778874,8662706778885) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw525,pw556,![pw564,pw565,pw566,pw567]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw78.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111100 : Fin 3 → ℚ := ![(60615065/16777216:ℚ), (-6494567/2097152:ℚ), (-902367/262144:ℚ)]

private def mixed_111111100 : ℚ := (128355/32768:ℚ)

private def form_111111100 : CornerBilinear := cornerBilinearOf 0 shift_111111100 mixed_111111100

private theorem check_111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111100) (cross:=mixed_111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111100) (ps:=profiles) box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt132 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw78,pw48,pw110] (by decide +kernel) (gx:=gap42Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw568 := cornerPower qLo qHi (16740783/16777216:ℚ) (9965603201783,9965603201786) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (14716497/16777216:ℚ) (8124397175708,8124397175722) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (16813649/16777216:ℚ) (10034440519929,10034440519932) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw525,pw0,![pw568,pw569,pw570,pw569]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw35.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111101 : Fin 3 → ℚ := ![(95439575/16777216:ℚ), (-11144387/2097152:ℚ), (-2965551/524288:ℚ)]

private def mixed_111111101 : ℚ := (51463/8192:ℚ)

private def form_111111101 : CornerBilinear := cornerBilinearOf 0 shift_111111101 mixed_111111101

private theorem check_111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111101) (cross:=mixed_111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111101) (ps:=profiles) box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt130 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw88,pw48,pw35] (by decide +kernel) (gx:=gap42Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_11111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def pw571 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw571,pw572,pw572,pw572]⟩

private def shift_11111111 : Fin 3 → ℚ := ![(4834571/4194304:ℚ), (-223083/1048576:ℚ), (-1340847/2097152:ℚ)]

private def mixed_11111111 : ℚ := (165439/262144:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 0 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt135 pt131 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw110,pw48,pw48] (by decide +kernel) (gx:=gap45Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (99/320:ℚ), (61/320:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (337/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (5/16:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (133/400:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(757/1600:ℚ), (99/320:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (3/16:ℚ), (21/1600:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (61/320:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (5/16:ℚ), (3/16:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(217973341/1000000000:ℚ), (41628461/125000000:ℚ), (448998971/1000000000:ℚ)], ![(218055359/1000000000:ℚ), (78777107/250000000:ℚ), (466836213/1000000000:ℚ)], ![(214761483/1000000000:ℚ), (42041003/125000000:ℚ), (448910493/1000000000:ℚ)], ![(7811743/40000000:ℚ), (337071123/1000000000:ℚ), (233817651/500000000:ℚ)], ![(21495177/100000000:ℚ), (41767241/125000000:ℚ), (225455151/500000000:ℚ)], ![(198227741/1000000000:ℚ), (19871001/62500000:ℚ), (483836243/1000000000:ℚ)], ![(49622159/250000000:ℚ), (315830201/1000000000:ℚ), (485681163/1000000000:ℚ)], ![(195402651/1000000000:ℚ), (318712699/1000000000:ℚ), (9717693/20000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip110111Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(47/100:ℚ), (99/320:ℚ), (61/320:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (99/320:ℚ), (337/1600:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (5/16:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (133/400:ℚ), (3/16:ℚ), (1/100:ℚ)], ![(757/1600:ℚ), (99/320:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (3/16:ℚ), (21/1600:ℚ)], ![(49/100:ℚ), (99/320:ℚ), (61/320:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (5/16:ℚ), (3/16:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(217973341/1000000000:ℚ), (41628461/125000000:ℚ), (448998971/1000000000:ℚ)], ![(218055359/1000000000:ℚ), (78777107/250000000:ℚ), (466836213/1000000000:ℚ)], ![(214761483/1000000000:ℚ), (42041003/125000000:ℚ), (448910493/1000000000:ℚ)], ![(7811743/40000000:ℚ), (337071123/1000000000:ℚ), (233817651/500000000:ℚ)], ![(21495177/100000000:ℚ), (41767241/125000000:ℚ), (225455151/500000000:ℚ)], ![(198227741/1000000000:ℚ), (19871001/62500000:ℚ), (483836243/1000000000:ℚ)], ![(49622159/250000000:ℚ), (315830201/1000000000:ℚ), (485681163/1000000000:ℚ)], ![(195402651/1000000000:ℚ), (318712699/1000000000:ℚ), (9717693/20000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamThinStrip110111Chart0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

