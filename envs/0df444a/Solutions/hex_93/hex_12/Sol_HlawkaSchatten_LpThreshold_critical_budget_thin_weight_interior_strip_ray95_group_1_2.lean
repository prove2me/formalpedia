-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:36:24.383443+00:00
-- url     : https://prove2.me/submissions/2f6ded36-b4ac-42ac-9619-8d53af721c59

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

namespace HlawkaSeamThinStrip111011Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (71/160:ℚ), (9/160:ℚ), (3/100:ℚ)],![(42842083/500000000:ℚ), (14043903/31250000:ℚ), (232455469/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (71/160:ℚ), (61/800:ℚ), (1/100:ℚ)],![(85927197/1000000000:ℚ), (446790231/1000000000:ℚ), (116820643/250000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)],![(18158233/250000000:ℚ), (460939829/1000000000:ℚ), (466427239/1000000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)],![(59765143/1000000000:ℚ), (18854153/40000000:ℚ), (58610129/125000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)],![(59823647/1000000000:ℚ), (471973951/1000000000:ℚ), (234101201/500000000:ℚ)]⟩,
  ⟨![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)],![(26494981/500000000:ℚ), (118871339/250000000:ℚ), (235762341/500000000:ℚ)]⟩,
  ⟨![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)],![(72637531/1000000000:ℚ), (226899683/500000000:ℚ), (473563103/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)],![(65887331/1000000000:ℚ), (455527233/1000000000:ℚ), (119646359/250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (71/160:ℚ), (9/160:ℚ), (1/100:ℚ)],![(66042739/1000000000:ℚ), (451590643/1000000000:ℚ), (241183309/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)],![(13248541/250000000:ℚ), (461561989/1000000000:ℚ), (485443847/1000000000:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def box_00000 : RayRectangle := box_0000.half false false

private def box_000000 : RayRectangle := box_00000.half true false

private def box_0000000 : RayRectangle := box_000000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (30512595/33554432:ℚ) (8601761833890,8601761833902) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (36596269/33554432:ℚ) (11474462589304,11474462589317) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (25301641/33554432:ℚ) (6392661253908,6392661253930) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (33418615/33554432:ℚ) (9935922067023,9935922067027) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (33690249/33554432:ℚ) (10064229832300,10064229832303) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3570417/4194304:ℚ) (7747225486203,7747225486220) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4293903/4194304:ℚ) (10378974683809,10378974683815) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (4094705/4194304:ℚ) (9626253479575,9626253479581) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (24395549/33554432:ℚ) (6033633242057,6033633242081) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (30130403/33554432:ℚ) (8431619612743,8431619612756) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (32784157/33554432:ℚ) (9638607003708,9638607003714) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (28589853/33554432:ℚ) (7758627945736,7758627945753) (by decide +kernel)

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

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0000000 : Fin 3 → ℚ := ![(44233267/16777216:ℚ), (4320561/2097152:ℚ), (3664343/2097152:ℚ)]

private def mixed_0000000 : ℚ := (1043167/524288:ℚ)

private def form_0000000 : CornerBilinear := cornerBilinearOf 0 shift_0000000 mixed_0000000

private theorem check_0000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000) (cross:=mixed_0000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000) (ps:=profiles) box_0000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000001 : RayRectangle := box_000000.half false true

private def pw23 := cornerPower qLo qHi (6554155/8388608:ℚ) (6762924030621,6762924030642) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (8125909/8388608:ℚ) (9508216764880,9508216764886) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (8651307/8388608:ℚ) (10500876187276,10500876187283) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw23,pw24,pw23,pw25]⟩

private def pw26 := cornerPower qLo qHi (5612599/8388608:ℚ) (5289115071131,5289115071156) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (6970313/8388608:ℚ) (7456059908709,7456059908726) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (7709751/8388608:ℚ) (8748061756895,8748061756906) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw26,pw27,pw28,pw28]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_0000001 : Fin 3 → ℚ := ![(5871539/4194304:ℚ), (84793/131072:ℚ), (1418729/2097152:ℚ)]

private def mixed_0000001 : ℚ := (401563/524288:ℚ)

private def form_0000001 : CornerBilinear := cornerBilinearOf 0 shift_0000001 mixed_0000001

private theorem check_0000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001) (cross:=mixed_0000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001) (ps:=profiles) box_0000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw21,pw22,pw29] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 false check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half true true

private def pw30 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (19150579/33554432:ℚ) (4111060624160,4111060624187) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (31181069/33554432:ℚ) (8902353837290,8902353837300) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (35927795/33554432:ℚ) (11144042323069,11144042323080) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (16874601/33554432:ℚ) (3364052258206,3364052258234) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (25068439/33554432:ℚ) (6299526788219,6299526788241) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (33651817/33554432:ℚ) (10046039386003,10046039386007) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (25263209/33554432:ℚ) (6377277867310,6377277867332) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw38.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_000001 : Fin 3 → ℚ := ![(19123895/16777216:ℚ), (767215/1048576:ℚ), (172155/2097152:ℚ)]

private def mixed_000001 : ℚ := (575267/1048576:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 0 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt5 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw22,pw20,pw19] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 true check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def box_000010 : RayRectangle := box_00001.half true false

private def pw40 := cornerPower qLo qHi (5582373/8388608:ℚ) (5244040297703,5244040297728) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (7000539/8388608:ℚ) (7507370488349,7507370488367) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (9776677/8388608:ℚ) (12746829387881,12746829387905) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw40,pw41,pw40,pw42]⟩

private def pw43 := cornerPower qLo qHi (18217425/33554432:ℚ) (3798116209173,3798116209201) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (23725615/33554432:ℚ) (5773135760989,5773135761014) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (26606033/33554432:ℚ) (6922830515893,6922830515913) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (34994641/33554432:ℚ) (10688781082756,10688781082764) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw49 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_000010 : Fin 3 → ℚ := ![(189335/262144:ℚ), (-269049/1048576:ℚ), (-609449/4194304:ℚ)]

private def mixed_000010 : ℚ := (-345843/1048576:ℚ)

private def form_000010 : CornerBilinear := cornerBilinearOf 0 shift_000010 mixed_000010

private theorem check_000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000010) (cross:=mixed_000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000010) (ps:=profiles) box_000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw48,pw19,pw49] (by decide +kernel) (gx:=gap3Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_000011 : RayRectangle := box_00001.half true true

private def box_0000110 : RayRectangle := box_000011.half false false

private def pw50 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (20508349/33554432:ℚ) (4582522420366,4582522420393) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (25628995/33554432:ℚ) (6524246457740,6524246457762) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (28896957/33554432:ℚ) (7891134622055,7891134622071) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (33091261/33554432:ℚ) (9782103546799,9782103546804) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw50,pw3,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (8198399/16777216:ℚ) (3214335259737,3214335259765) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (10675969/16777216:ℚ) (4884857548864,4884857548891) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (16587007/16777216:ℚ) (9820904206009,9820904206013) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (14489855/16777216:ℚ) (7926981682023,7926981682038) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw50,pw30,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw59.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw60 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_0000110 : Fin 3 → ℚ := ![(37204337/16777216:ℚ), (4547837/2097152:ℚ), (7403973/4194304:ℚ)]

private def mixed_0000110 : ℚ := (366061/131072:ℚ)

private def form_0000110 : CornerBilinear := cornerBilinearOf 0 shift_0000110 mixed_0000110

private theorem check_0000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000110) (cross:=mixed_0000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000110) (ps:=profiles) box_0000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw61,pw21,pw22] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0000111 : RayRectangle := box_000011.half false true

private def pw62 := cornerPower qLo qHi (14466477/33554432:ℚ) (2635573494570,2635573494596) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (19087955/33554432:ℚ) (4089773548450,4089773548478) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (31243693/33554432:ℚ) (8930708769559,8930708769568) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw62,pw63,pw64,pw64]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw38.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000111 : Fin 3 → ℚ := ![(18905337/16777216:ℚ), (888037/2097152:ℚ), (235721/524288:ℚ)]

private def mixed_0000111 : ℚ := (360603/524288:ℚ)

private def form_0000111 : CornerBilinear := cornerBilinearOf 0 shift_0000111 mixed_0000111

private theorem check_0000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000111) (cross:=mixed_0000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000111) (ps:=profiles) box_0000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw39,pw22,pw29] (by decide +kernel) (gx:=gap5Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000011 :=
  adaptiveCornerCheck_split box_000011 false check_0000110 check_0000111

private theorem check_00001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_split box_00001 true check_000010 check_000011

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def box_000100 : RayRectangle := box_00010.half false false

private def pw65 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (1909345/4194304:ℚ) (2872755432685,2872755432713) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (3333535/4194304:ℚ) (6948518970243,6948518970263) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (5055073/4194304:ℚ) (13442776877516,13442776877546) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw65,![pw66,pw67,pw68,pw66]⟩

private def pw69 := cornerPower qLo qHi (11852529/33554432:ℚ) (1921736533063,1921736533087) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (21701903/33554432:ℚ) (5012363515832,5012363515859) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (37018353/33554432:ℚ) (11684924573927,11684924573942) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (20241137/33554432:ℚ) (4488249352263,4488249352290) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw65,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw73.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_000100 : Fin 3 → ℚ := ![(9902221/16777216:ℚ), (-93545/1048576:ℚ), (-4266527/4194304:ℚ)]

private def mixed_000100 : ℚ := (-1146253/1048576:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt13 pt7 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw19,pw75,pw39] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half false true

private def box_0001010 : RayRectangle := box_000101.half true false

private def pw76 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1719929/4194304:ℚ) (2434348445906,2434348445932) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (2998663/4194304:ℚ) (5875162169411,5875162169435) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (4341369/4194304:ℚ) (10561407767862,10561407767869) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (2768505/4194304:ℚ) (5176659937244,5176659937270) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw76,![pw77,pw78,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (12439685/33554432:ℚ) (2074796248964,2074796248989) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (16920443/33554432:ℚ) (3378548538472,3378548538499) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (33411205/33554432:ℚ) (9932430432636,9932430432640) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (29216901/33554432:ℚ) (8030060220475,8030060220490) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw30,pw76,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw85.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_0001010 : Fin 3 → ℚ := ![(27027293/16777216:ℚ), (767461/524288:ℚ), (1123557/1048576:ℚ)]

private def mixed_0001010 : ℚ := (1088377/524288:ℚ)

private def form_0001010 : CornerBilinear := cornerBilinearOf 0 shift_0001010 mixed_0001010

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010) (cross:=mixed_0001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010) (ps:=profiles) box_0001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw18,pw29,pw19] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0001011 : RayRectangle := box_000101.half true true

private def pw87 := cornerPower qLo qHi (8473625/33554432:ℚ) (1129012058446,1129012058465) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (16692199/33554432:ℚ) (3306600868186,3306600868213) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (33639449/33554432:ℚ) (10040188008244,10040188008248) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (25250841/33554432:ℚ) (6372330170272,6372330170295) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw30,pw65,![pw87,pw88,pw89,pw90]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw73.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_0001011 : Fin 3 → ℚ := ![(2324285/16777216:ℚ), (-1651457/2097152:ℚ), (-2993611/1048576:ℚ)]

private def mixed_0001011 : ℚ := (-2059157/524288:ℚ)

private def form_0001011 : CornerBilinear := cornerBilinearOf 0 shift_0001011 mixed_0001011

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011) (cross:=mixed_0001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011) (ps:=profiles) box_0001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt14 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw92,pw93,pw16] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 false check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw94 := cornerPower qLo qHi (13373327/33554432:ℚ) (2326970906956,2326970906982) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (24375409/33554432:ℚ) (6025740246111,6025740246134) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (42733455/33554432:ℚ) (14670664138327,14670664138368) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw94,pw95,pw96,pw94]⟩

private def pw97 := cornerPower qLo qHi (6641339/33554432:ℚ) (767340297001,767340297017) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (14330181/33554432:ℚ) (2596325770003,2596325770030) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (36001467/33554432:ℚ) (11180282804327,11180282804339) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (23418555/33554432:ℚ) (5655161709820,5655161709845) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw30,pw17,![pw97,pw98,pw99,pw100]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw38.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw101.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_000110 : Fin 3 → ℚ := ![(3730857/4194304:ℚ), (1725767/8388608:ℚ), (334013/2097152:ℚ)]

private def mixed_000110 : ℚ := (69147/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 0 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt18 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw47,pw103,pw39] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def pw104 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (11499717/33554432:ℚ) (1831863032336,1831863032360) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (22054715/33554432:ℚ) (5142130027055,5142130027081) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (45054149/33554432:ℚ) (15953326964488,15953326964541) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw0,pw104,![pw105,pw106,pw107,pw105]⟩

private def pw108 := cornerPower qLo qHi (608023/4194304:ℚ) (468412758549,468412758562) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (1489129/4194304:ℚ) (1937307880265,1937307880289) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (4802327/4194304:ℚ) (12393182255908,12393182255929) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (2705175/4194304:ℚ) (4990233270278,4990233270305) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw30,pw104,![pw108,pw109,pw110,pw111]⟩

private def gap11Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw112 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw113 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_000111 : Fin 3 → ℚ := ![(15005867/16777216:ℚ), (1753075/8388608:ℚ), (104113/524288:ℚ)]

private def mixed_000111 : ℚ := (96455/1048576:ℚ)

private def form_000111 : CornerBilinear := cornerBilinearOf 0 shift_000111 mixed_000111

private theorem check_000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111) (cross:=mixed_000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111) (ps:=profiles) box_000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw18,pw113,pw92] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def pw114 := cornerPower qLo qHi (17238463/33554432:ℚ) (3479745293387,3479745293414) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (24704577/33554432:ℚ) (6155220598008,6155220598031) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (42404287/33554432:ℚ) (14491958694924,14491958694963) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw65,pw0,![pw114,pw115,pw114,pw116]⟩

private def pw117 := cornerPower qLo qHi (1291925/4194304:ℚ) (1546729445455,1546729445478) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (1853803/4194304:ℚ) (2741436076193,2741436076219) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (3389077/4194304:ℚ) (7132907615117,7132907615136) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (4437653/4194304:ℚ) (10935060149801,10935060149811) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw65,pw30,![pw117,pw118,pw119,pw120]⟩

private def shift_00100 : Fin 3 → ℚ := ![(4259607/4194304:ℚ), (1023179/4194304:ℚ), (2445497/8388608:ℚ)]

private def mixed_00100 : ℚ := (59997/131072:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw61,pw19,pw103] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half false true

private def pw121 := cornerPower qLo qHi (13512237/33554432:ℚ) (2365396405305,2365396405331) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (20042195/33554432:ℚ) (4418532851706,4418532851733) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (47066669/33554432:ℚ) (17097466067162,17097466067227) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw104,pw0,![pw121,pw122,pw121,pw123]⟩

private def pw124 := cornerPower qLo qHi (2935213/16777216:ℚ) (631038935255,631038935270) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (5453395/16777216:ℚ) (1684435521318,1684435521342) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (11323821/16777216:ℚ) (5362956387785,5362956387810) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (19712429/16777216:ℚ) (12911582199925,12911582199950) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw104,pw30,![pw124,pw125,pw126,pw127]⟩

private def gap12Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_00101 : Fin 3 → ℚ := ![(15005831/16777216:ℚ), (-504709/2097152:ℚ), (746797/8388608:ℚ)]

private def mixed_00101 : ℚ := (-184687/524288:ℚ)

private def form_00101 : CornerBilinear := cornerBilinearOf 0 shift_00101 mixed_00101

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101) (cross:=mixed_00101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101) (ps:=profiles) box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw18,pw47,pw128] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def box_0011000 : RayRectangle := box_001100.half false false

private def box_00110000 : RayRectangle := box_0011000.half true false

private def pw129 := cornerPower qLo qHi (6270967/16777216:ℚ) (2101891037979,2101891038004) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (8409097/16777216:ℚ) (3346246674778,3346246674806) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (14659575/16777216:ℚ) (8074647072239,8074647072253) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (16756727/16777216:ℚ) (9980650725820,9980650725823) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw76,pw30,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (5262089/16777216:ℚ) (1591745306888,1591745306911) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (7320823/16777216:ℚ) (2686333468624,2686333468651) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (15747849/16777216:ℚ) (9045147731898,9045147731908) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw133,pw134,pw135,pw135]⟩

private def shift_00110000 : Fin 3 → ℚ := ![(15582929/16777216:ℚ), (208753/2097152:ℚ), (13313/262144:ℚ)]

private def mixed_00110000 : ℚ := (2259/65536:ℚ)

private def form_00110000 : CornerBilinear := cornerBilinearOf 0 shift_00110000 mixed_00110000

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110000) (cross:=mixed_00110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110000) (ps:=profiles) box_00110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt16 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw74,pw22,pw22] (by decide +kernel) (gx:=gap7Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_00110001 : RayRectangle := box_0011000.half true true

private def pw136 := cornerPower qLo qHi (2067325/8388608:ℚ) (1086168484142,1086168484161) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (3175555/8388608:ℚ) (2144625451837,2144625451862) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (8358781/8388608:ℚ) (9943702830789,9943702830793) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (7310205/8388608:ℚ) (8040482209927,8040482209942) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw76,pw65,![pw136,pw137,pw138,pw139]⟩

private def shift_00110001 : Fin 3 → ℚ := ![(30190877/16777216:ℚ), (5315191/2097152:ℚ), (1243955/524288:ℚ)]

private def mixed_00110001 : ℚ := (855591/131072:ℚ)

private def form_00110001 : CornerBilinear := cornerBilinearOf 0 shift_00110001 mixed_00110001

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110001) (cross:=mixed_00110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110001) (ps:=profiles) box_00110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw86,pw21,pw48] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 true check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half false true

private def pw140 := cornerPower qLo qHi (6641605/33554432:ℚ) (767389009238,767389009254) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (10135611/33554432:ℚ) (1499609086855,1499609086877) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (31807429/33554432:ℚ) (9187451730622,9187451730630) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw140,pw141,pw142,pw142]⟩

private def shift_0011001 : Fin 3 → ℚ := ![(8813657/8388608:ℚ), (131037/262144:ℚ), (1658187/4194304:ℚ)]

private def mixed_0011001 : ℚ := (578839/524288:ℚ)

private def form_0011001 : CornerBilinear := cornerBilinearOf 0 shift_0011001 mixed_0011001

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001) (cross:=mixed_0011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001) (ps:=profiles) box_0011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt23 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw86,pw22,pw29] (by decide +kernel) (gx:=gap8Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 false check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def box_00110100 : RayRectangle := box_0011010.half false false

private def pw143 := cornerPower qLo qHi (5008309/33554432:ℚ) (490600308680,490600308693) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (11768907/33554432:ℚ) (1900291615354,1900291615378) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (34368437/33554432:ℚ) (10387218939205,10387218939210) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (25979829/33554432:ℚ) (6666365255251,6666365255272) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw76,pw17,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_00110100 : Fin 3 → ℚ := ![(9339329/16777216:ℚ), (-964583/2097152:ℚ), (-2724977/1048576:ℚ)]

private def mixed_00110100 : ℚ := (-1428705/262144:ℚ)

private def form_00110100 : CornerBilinear := cornerBilinearOf 0 shift_00110100 mixed_00110100

private theorem check_00110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110100) (cross:=mixed_00110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110100) (ps:=profiles) box_00110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw38,pw20,pw16] (by decide +kernel) (gx:=gap7Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_00110101 : RayRectangle := box_0011010.half false true

private def pw148 := cornerPower qLo qHi (4159669/33554432:ℚ) (365534672787,365534672799) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (8423243/33554432:ℚ) (1118391014448,1118391014467) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (33519797/33554432:ℚ) (9983644902412,9983644902415) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (29325493/33554432:ℚ) (8077416011030,8077416011045) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw65,pw17,![pw148,pw149,pw150,pw151]⟩

private def shift_00110101 : Fin 3 → ℚ := ![(18315779/16777216:ℚ), (2027567/2097152:ℚ), (586663/1048576:ℚ)]

private def mixed_00110101 : ℚ := (779055/262144:ℚ)

private def form_00110101 : CornerBilinear := cornerBilinearOf 0 shift_00110101 mixed_00110101

private theorem check_00110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110101) (cross:=mixed_00110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110101) (ps:=profiles) box_00110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw112,pw21,pw48] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_split box_0011010 false check_00110100 check_00110101

private def box_0011011 : RayRectangle := box_001101.half true true

private def box_00110110 : RayRectangle := box_0011011.half true false

private def pw152 := cornerPower qLo qHi (2872441/16777216:ℚ) (609783582501,609783582516) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (6564743/16777216:ℚ) (2260082778685,2260082778710) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (18601081/16777216:ℚ) (11777017104869,11777017104885) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (11261049/16777216:ℚ) (5315913824288,5315913824314) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (2576433/33554432:ℚ) (171077582910,171077582918) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (7909327/33554432:ℚ) (1012187835665,1012187835684) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (34033713/33554432:ℚ) (10227335017526,10227335017530) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (27742257/33554432:ℚ) (7397232306788,7397232306806) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw65,pw15,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw161 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw161.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw162 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_00110110 : Fin 3 → ℚ := ![(13915185/16777216:ℚ), (84769/1048576:ℚ), (-1221439/1048576:ℚ)]

private def mixed_00110110 : ℚ := (-686779/262144:ℚ)

private def form_00110110 : CornerBilinear := cornerBilinearOf 0 shift_00110110 mixed_00110110

private theorem check_00110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110110) (cross:=mixed_00110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110110) (ps:=profiles) box_00110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt32 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw91,pw93,pw16] (by decide +kernel) (gx:=gap6Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_00110111 : RayRectangle := box_0011011.half true true

private def pw163 := cornerPower qLo qHi (1775607/33554432:ℚ) (94830718450,94830718456) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (6613001/33554432:ℚ) (762157336616,762157336633) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (35330039/33554432:ℚ) (10851605755791,10851605755800) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (26941431/33554432:ℚ) (7061659000261,7061659000280) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw65,pw104,![pw163,pw164,pw165,pw166]⟩

private def gap14Cap : ℚ := 4*(pw160.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw160 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw167 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw168 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00110111 : Fin 3 → ℚ := ![(7732123/8388608:ℚ), (1105727/4194304:ℚ), (163811/524288:ℚ)]

private def mixed_00110111 : ℚ := (39/128:ℚ)

private def form_00110111 : CornerBilinear := cornerBilinearOf 0 shift_00110111 mixed_00110111

private theorem check_00110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110111) (cross:=mixed_00110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110111) (ps:=profiles) box_00110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt21 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw167,pw112,pw168,pw61] (by decide +kernel) (gx:=gap6Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_split box_0011011 true check_00110110 check_00110111

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def box_0011100 : RayRectangle := box_001110.half false false

private def pw169 := cornerPower qLo qHi (1918093/8388608:ℚ) (964548233742,964548233760) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (3324787/8388608:ℚ) (2306546673255,2306546673281) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (6112397/8388608:ℚ) (6054830310431,6054830310455) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (9258125/8388608:ℚ) (11692003065250,11692003065265) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw17,pw30,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (71303/524288:ℚ) (423340715622,423340715634) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (125305/524288:ℚ) (1034629615273,1034629615291) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (464519/524288:ℚ) (8254374548699,8254374548712) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (530055/524288:ℚ) (10174900835290,10174900835294) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw17,pw65,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_0011100 : Fin 3 → ℚ := ![(8369115/8388608:ℚ), (301877/1048576:ℚ), (1670139/4194304:ℚ)]

private def mixed_0011100 : ℚ := (584815/524288:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt29 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw177,pw102,pw48,pw93] (by decide +kernel) (gx:=gap10Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half false true

private def pw178 := cornerPower qLo qHi (1159557/16777216:ℚ) (144798966395,144798966402) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (3034747/16777216:ℚ) (665289944978,665289944993) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (13742469/16777216:ℚ) (7288780445597,7288780445616) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (17936773/16777216:ℚ) (11117384109859,11117384109870) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw104,pw65,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_0011101 : Fin 3 → ℚ := ![(7772509/8388608:ℚ), (-294729/1048576:ℚ), (40187/262144:ℚ)]

private def mixed_0011101 : ℚ := (-110583/131072:ℚ)

private def form_0011101 : CornerBilinear := cornerBilinearOf 0 shift_0011101 mixed_0011101

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011101) (cross:=mixed_0011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011101) (ps:=profiles) box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt25 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw112,pw182,pw49] (by decide +kernel) (gx:=gap11Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 false check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def box_001111000 : RayRectangle := box_00111100.half false false

private def pw183 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (5704917/33554432:ℚ) (603073806568,603073806582) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (8975147/33554432:ℚ) (1236741081122,1236741081142) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (30870741/33554432:ℚ) (8762335143984,8762335143995) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (32967893/33554432:ℚ) (9724364927436,9724364927441) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw183,pw65,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (3785861/33554432:ℚ) (314856706946,314856706956) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (6699899/33554432:ℚ) (778091811411,778091811427) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (33145989/33554432:ℚ) (9807757688298,9807757688302) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (31048837/33554432:ℚ) (8842591154884,8842591154894) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw183,pw17,![pw188,pw189,pw190,pw191]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw167.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111000 : Fin 3 → ℚ := ![(19211237/16777216:ℚ), (77353/65536:ℚ), (116671/131072:ℚ)]

private def mixed_001111000 : ℚ := (8795/2048:ℚ)

private def form_001111000 : CornerBilinear := cornerBilinearOf 0 shift_001111000 mixed_001111000

private theorem check_001111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111000) (cross:=mixed_001111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111000) (ps:=profiles) box_001111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw177,pw22,pw22] (by decide +kernel) (gx:=gap15Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_001111001 : RayRectangle := box_00111100.half false true

private def pw192 := cornerPower qLo qHi (2881061/33554432:ℚ) (204228826730,204228826738) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (5507547/33554432:ℚ) (570341031773,570341031787) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (32241189/33554432:ℚ) (9386822062467,9386822062474) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw192,pw193,pw194,pw194]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw101.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111001 : Fin 3 → ℚ := ![(4159949/4194304:ℚ), (380501/1048576:ℚ), (888271/2097152:ℚ)]

private def mixed_001111001 : ℚ := (236725/131072:ℚ)

private def form_001111001 : CornerBilinear := cornerBilinearOf 0 shift_001111001 mixed_001111001

private theorem check_001111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111001) (cross:=mixed_001111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111001) (ps:=profiles) box_001111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt36 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw167,pw147,pw22,pw21] (by decide +kernel) (gx:=gap16Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100 :=
  adaptiveCornerCheck_split box_00111100 false check_001111000 check_001111001

private def box_00111101 : RayRectangle := box_0011110.half true true

private def box_001111010 : RayRectangle := box_00111101.half true false

private def pw195 := cornerPower qLo qHi (984523/16777216:ℚ) (111719283904,111719283910) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (2161205/16777216:ℚ) (388459227813,388459227825) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (16713163/16777216:ℚ) (9939556015215,9939556015218) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (15664587/16777216:ℚ) (8969466595557,8969466595567) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw195,pw196,pw197,pw198]⟩

private def shift_001111010 : Fin 3 → ℚ := ![(17898081/16777216:ℚ), (1080493/1048576:ℚ), (403891/524288:ℚ)]

private def mixed_001111010 : ℚ := (671221/131072:ℚ)

private def form_001111010 : CornerBilinear := cornerBilinearOf 0 shift_001111010 mixed_001111010

private theorem check_001111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111010) (cross:=mixed_001111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111010) (ps:=profiles) box_001111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw147,pw21,pw48] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_001111011 : RayRectangle := box_00111101.half true true

private def box_0011110110 : RayRectangle := box_001111011.half true false

private def pw199 := cornerPower qLo qHi (271337/4194304:ℚ) (130388845076,130388845083) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (908311/4194304:ℚ) (884933764749,884933764767) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (4334569/4194304:ℚ) (10535200366134,10535200366140) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (3417065/4194304:ℚ) (7226496130115,7226496130133) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw65,pw160,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (122465/4194304:ℚ) (36952225413,36952225418) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (532895/4194304:ℚ) (380053432432,380053432443) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (4185697/4194304:ℚ) (9967495006941,9967495006944) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (3792481/4194304:ℚ) (8524703880069,8524703880081) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw17,pw160,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw208 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw208.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw208 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw209 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_0011110110 : Fin 3 → ℚ := ![(14993045/16777216:ℚ), (322587/2097152:ℚ), (-1048627/524288:ℚ)]

private def mixed_0011110110 : ℚ := (-583589/65536:ℚ)

private def form_0011110110 : CornerBilinear := cornerBilinearOf 0 shift_0011110110 mixed_0011110110

private theorem check_0011110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110110) (cross:=mixed_0011110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110110) (ps:=profiles) box_0011110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw73,pw29,pw19] (by decide +kernel) (gx:=gap10Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_0011110111 : RayRectangle := box_001111011.half true true

private def pw210 := cornerPower qLo qHi (218749/16777216:ℚ) (10296844959,10296844962) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (1878403/16777216:ℚ) (311035406650,311035406660) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (16995965/16777216:ℚ) (10207441308536,10207441308540) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (14898813/16777216:ℚ) (8284499849968,8284499849981) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw17,pw104,![pw210,pw211,pw212,pw213]⟩

private def gap18Cap : ℚ := 4*(pw207.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw207 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011110111 : Fin 3 → ℚ := ![(15876605/16777216:ℚ), (759043/2097152:ℚ), (-165067/524288:ℚ)]

private def mixed_0011110111 : ℚ := (-147133/65536:ℚ)

private def form_0011110111 : CornerBilinear := cornerBilinearOf 0 shift_0011110111 mixed_0011110111

private theorem check_0011110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110111) (cross:=mixed_0011110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110111) (ps:=profiles) box_0011110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt34 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw162,pw29,pw182] (by decide +kernel) (gx:=gap10Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_001111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111011 :=
  adaptiveCornerCheck_split box_001111011 true check_0011110110 check_0011110111

private theorem check_00111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111101 :=
  adaptiveCornerCheck_split box_00111101 true check_001111010 check_001111011

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def box_001111100 : RayRectangle := box_00111110.half false false

private def pw214 := cornerPower qLo qHi (1579655/16777216:ℚ) (236362516829,236362516838) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (3663225/16777216:ℚ) (896535608947,896535608965) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (14162567/16777216:ℚ) (7645075140539,7645075140556) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (17308295/16777216:ℚ) (10506341302227,10506341302234) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw15,pw65,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (466541/8388608:ℚ) (102609818727,102609818734) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1106323/8388608:ℚ) (403215647352,403215647364) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (7806573/8388608:ℚ) (8922826595735,8922826595744) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (8330861/8388608:ℚ) (9891111409309,9891111409313) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_001111100 : Fin 3 → ℚ := ![(8362261/8388608:ℚ), (26429/65536:ℚ), (1193191/2097152:ℚ)]

private def mixed_001111100 : ℚ := (389185/131072:ℚ)

private def form_001111100 : CornerBilinear := cornerBilinearOf 0 shift_001111100 mixed_001111100

private theorem check_001111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111100) (cross:=mixed_001111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111100) (ps:=profiles) box_001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt40 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw222,pw73,pw48,pw29] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_001111101 : RayRectangle := box_00111110.half false true

private def pw223 := cornerPower qLo qHi (732031/33554432:ℚ) (23282409898,23282409902) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (3462273/33554432:ℚ) (273282036513,273282036522) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (30092159/33554432:ℚ) (8414663469390,8414663469403) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (34286463/33554432:ℚ) (10347978717941,10347978717946) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw104,pw17,![pw223,pw224,pw225,pw226]⟩

private def shift_001111101 : Fin 3 → ℚ := ![(3980541/4194304:ℚ), (-189747/524288:ℚ), (510069/2097152:ℚ)]

private def mixed_001111101 : ℚ := (-293937/131072:ℚ)

private def form_001111101 : CornerBilinear := cornerBilinearOf 0 shift_001111101 mixed_001111101

private theorem check_001111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111101) (cross:=mixed_001111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111101) (ps:=profiles) box_001111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt37 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw162,pw19,pw20] (by decide +kernel) (gx:=gap14Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_split box_00111110 false check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def box_0011111100 : RayRectangle := box_001111110.half true false

private def pw227 := cornerPower qLo qHi (139909/4194304:ℚ) (45635707706,45635707710) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (384379/4194304:ℚ) (226447234419,226447234428) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (4072069/4194304:ℚ) (9542046120645,9542046120651) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw227,pw228,pw229,pw229]⟩

private def shift_0011111100 : Fin 3 → ℚ := ![(16464945/16777216:ℚ), (363925/1048576:ℚ), (466807/1048576:ℚ)]

private def mixed_0011111100 : ℚ := (165123/65536:ℚ)

private def form_0011111100 : CornerBilinear := cornerBilinearOf 0 shift_0011111100 mixed_0011111100

private theorem check_0011111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111100) (cross:=mixed_0011111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111100) (ps:=profiles) box_0011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw167,pw22,pw22] (by decide +kernel) (gx:=gap13Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0011111101 : RayRectangle := box_001111110.half true true

private def box_00111111010 : RayRectangle := box_0011111101.half true false

private def pw230 := cornerPower qLo qHi (707267/33554432:ℚ) (22046464732,22046464736) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (2438461/33554432:ℚ) (156786146083,156786146091) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (33213123/33554432:ℚ) (9839261085294,9839261085298) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (32164547/33554432:ℚ) (9351480056153,9351480056160) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw15,pw160,![pw230,pw231,pw232,pw233]⟩

private def shift_00111111010 : Fin 3 → ℚ := ![(8688673/8388608:ℚ), (338361/262144:ℚ), (172401/131072:ℚ)]

private def mixed_00111111010 : ℚ := (577321/32768:ℚ)

private def form_00111111010 : CornerBilinear := cornerBilinearOf 0 shift_00111111010 mixed_00111111010

private theorem check_00111111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111010) (cross:=mixed_00111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111010) (ps:=profiles) box_00111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw222,pw22,pw22] (by decide +kernel) (gx:=gap13Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_00111111011 : RayRectangle := box_0011111101.half true true

private def pw234 := cornerPower qLo qHi (2283/33554432:ℚ) (2483558,2483561) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (2094869/33554432:ℚ) (123243843060,123243843066) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (33556715/33554432:ℚ) (10001078409371,10001078409374) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (31459563/33554432:ℚ) (9028705313451,9028705313460) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw15,pw104,![pw234,pw235,pw236,pw237]⟩

private def shift_00111111011 : Fin 3 → ℚ := ![(4086071/4194304:ℚ), (613361/1048576:ℚ), (-171729/262144:ℚ)]

private def mixed_00111111011 : ℚ := (-81381/16384:ℚ)

private def form_00111111011 : CornerBilinear := cornerBilinearOf 0 shift_00111111011 mixed_00111111011

private theorem check_00111111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111011) (cross:=mixed_00111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111011) (ps:=profiles) box_00111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw222,pw21,pw48] (by decide +kernel) (gx:=gap13Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0011111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111101 :=
  adaptiveCornerCheck_split box_0011111101 true check_00111111010 check_00111111011

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_split box_001111110 true check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw238 := cornerPower qLo qHi (103335/33554432:ℚ) (1045593318,1045593321) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (1993817/33554432:ℚ) (113955053757,113955053763) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (31560615/33554432:ℚ) (9074714477098,9074714477107) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (33657767/33554432:ℚ) (10048854816257,10048854816260) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw104,pw15,![pw238,pw239,pw240,pw241]⟩

private def shift_0011111110 : Fin 3 → ℚ := ![(16251855/16777216:ℚ), (150835/1048576:ℚ), (52485/131072:ℚ)]

private def mixed_0011111110 : ℚ := (29549/16384:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt48 pt47 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw222,pw22,pw21] (by decide +kernel) (gx:=gap14Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def box_001111111100 : RayRectangle := box_00111111110.half true false

private def pw242 := cornerPower qLo qHi (716499/33554432:ℚ) (22504313725,22504313729) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (2429229/33554432:ℚ) (155846368177,155846368184) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (32173779/33554432:ℚ) (9355734611284,9355734611292) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (33222355/33554432:ℚ) (9843596222657,9843596222661) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw160,pw15,![pw242,pw243,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (335253/33554432:ℚ) (6752694790,6752694794) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (1761899/33554432:ℚ) (93672974612,93672974618) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (32841109/33554432:ℚ) (9665159097687,9665159097692) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw160,pw160,![pw246,pw247,pw248,pw248]⟩

private def shift_001111111100 : Fin 3 → ℚ := ![(1024373/1048576:ℚ), (183033/524288:ℚ), (173801/524288:ℚ)]

private def mixed_001111111100 : ℚ := (30759/16384:ℚ)

private def form_001111111100 : CornerBilinear := cornerBilinearOf 0 shift_001111111100 mixed_001111111100

private theorem check_001111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111100) (cross:=mixed_001111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111100) (ps:=profiles) box_001111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw209,pw22,pw22] (by decide +kernel) (gx:=gap17Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_001111111101 : RayRectangle := box_00111111110.half true true

private def box_0011111111010 : RayRectangle := box_001111111101.half true false

private def pw249 := cornerPower qLo qHi (415557/33554432:ℚ) (9490463911,9490463915) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2205883/33554432:ℚ) (133754675824,133754675831) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (33445701/33554432:ℚ) (9948688998407,9948688998410) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (31872837/33554432:ℚ) (9217414187322,9217414187330) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw15,pw207,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (83617/16777216:ℚ) (2242550420,2242550424) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (702815/16777216:ℚ) (65480751377,65480751382) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (16598689/16777216:ℚ) (9831869217295,9831869217299) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (16336545/16777216:ℚ) (9586903075729,9586903075735) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw160,pw207,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw258 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw258.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111010 : Fin 3 → ℚ := ![(16651799/16777216:ℚ), (49957/65536:ℚ), (27227/32768:ℚ)]

private def mixed_0011111111010 : ℚ := (123691/8192:ℚ)

private def form_0011111111010 : CornerBilinear := cornerBilinearOf 0 shift_0011111111010 mixed_0011111111010

private theorem check_0011111111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111010) (cross:=mixed_0011111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111010) (ps:=profiles) box_0011111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt54 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw209,pw22,pw22] (by decide +kernel) (gx:=gap17Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_0011111111011 : RayRectangle := box_001111111101.half true true

private def pw259 := cornerPower qLo qHi (789/262144:ℚ) (1008267634,1008267637) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (8981/262144:ℚ) (47608972871,47608972875) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (261355/262144:ℚ) (9952337871676,9952337871680) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (253163/262144:ℚ) (9462462283610,9462462283616) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw160,pw104,![pw259,pw260,pw261,pw262]⟩

private def gap20Cap : ℚ := 4*(pw257.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw257 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111011 : Fin 3 → ℚ := ![(16572949/16777216:ℚ), (421013/524288:ℚ), (69483/131072:ℚ)]

private def mixed_0011111111011 : ℚ := (18131/1024:ℚ)

private def form_0011111111011 : CornerBilinear := cornerBilinearOf 0 shift_0011111111011 mixed_0011111111011

private theorem check_0011111111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111011) (cross:=mixed_0011111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111011) (ps:=profiles) box_0011111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt50 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw209,pw21,pw22] (by decide +kernel) (gx:=gap17Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_001111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111101 :=
  adaptiveCornerCheck_split box_001111111101 true check_0011111111010 check_0011111111011

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_split box_00111111110 true check_001111111100 check_001111111101

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def box_001111111110 : RayRectangle := box_00111111111.half true false

private def pw263 := cornerPower qLo qHi (50029/33554432:ℚ) (331176110,331176113) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (1098605/33554432:ℚ) (44307372380,44307372384) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (32455827/33554432:ℚ) (9486059871616,9486059871622) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (33504403/33554432:ℚ) (9976378827408,9976378827411) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw104,pw160,![pw263,pw264,pw265,pw266]⟩

private def shift_001111111110 : Fin 3 → ℚ := ![(16573823/16777216:ℚ), (45861/65536:ℚ), (92731/131072:ℚ)]

private def mixed_001111111110 : ℚ := (113941/8192:ℚ)

private def form_001111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111110 mixed_001111111110

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111110) (cross:=mixed_001111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111110) (ps:=profiles) box_001111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt51 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw209,pw22,pw21] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_001111111111 : RayRectangle := box_00111111111.half true true

private def box_0011111111110 : RayRectangle := box_001111111111.half false false

private def box_00111111111100 : RayRectangle := box_0011111111110.half true false

private def pw267 := cornerPower qLo qHi (170113/33554432:ℚ) (2304047488,2304047491) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (1402751/33554432:ℚ) (65268308109,65268308114) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (32675969/33554432:ℚ) (9588242012215,9588242012221) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (33200257/33554432:ℚ) (9833220679739,9833220679743) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw207,pw160,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (17267/16777216:ℚ) (184043193,184043196) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (507021/16777216:ℚ) (39024925183,39024925187) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (16532339/16777216:ℚ) (9769651525425,9769651525429) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw207,pw207,![pw271,pw272,pw273,pw273]⟩

private def shift_00111111111100 : Fin 3 → ℚ := ![(16575911/16777216:ℚ), (40471/65536:ℚ), (159005/262144:ℚ)]

private def mixed_00111111111100 : ℚ := (4055/512:ℚ)

private def form_00111111111100 : CornerBilinear := cornerBilinearOf 0 shift_00111111111100 mixed_00111111111100

private theorem check_00111111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111100) (cross:=mixed_00111111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111100) (ps:=profiles) box_00111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt55 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw161,pw22,pw22] (by decide +kernel) (gx:=gap19Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_00111111111101 : RayRectangle := box_0011111111110.half true true

private def pw274 := cornerPower qLo qHi (26771/8388608:ℚ) (1106352415,1106352418) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (157843/8388608:ℚ) (18416341279,18416341283) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (8361837/8388608:ℚ) (9949465503659,9949465503662) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (8230765/8388608:ℚ) (9703413479445,9703413479450) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw207,pw104,![pw274,pw275,pw276,pw277]⟩

private def shift_00111111111101 : Fin 3 → ℚ := ![(2083005/2097152:ℚ), (64013/65536:ℚ), (123567/131072:ℚ)]

private def mixed_00111111111101 : ℚ := (7913/256:ℚ)

private def form_00111111111101 : CornerBilinear := cornerBilinearOf 0 shift_00111111111101 mixed_00111111111101

private theorem check_00111111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111101) (cross:=mixed_00111111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111101) (ps:=profiles) box_00111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw161,pw22,pw22] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_0011111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111110 :=
  adaptiveCornerCheck_split box_0011111111110 true check_00111111111100 check_00111111111101

private def box_0011111111111 : RayRectangle := box_001111111111.half false true

private def box_00111111111110 : RayRectangle := box_0011111111111.half true false

private def pw278 := cornerPower qLo qHi (204935/33554432:ℚ) (3095145187,3095145190) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (729223/33554432:ℚ) (23141017268,23141017272) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (32825209/33554432:ℚ) (9657743506112,9657743506117) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (33349497/33554432:ℚ) (9903370866239,9903370866243) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw104,pw207,![pw278,pw279,pw280,pw281]⟩

private def shift_00111111111110 : Fin 3 → ℚ := ![(16417375/16777216:ℚ), (837/65536:ℚ), (53619/131072:ℚ)]

private def mixed_00111111111110 : ℚ := (-19327/4096:ℚ)

private def form_00111111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111111110 mixed_00111111111110

private theorem check_00111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111110) (cross:=mixed_00111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111110) (ps:=profiles) box_00111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt57 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw161,pw22,pw22] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_00111111111111 : RayRectangle := box_0011111111111.half true true

private def box_001111111111110 : RayRectangle := box_00111111111111.half false false

private def pw282 := cornerPower qLo qHi (77877/33554432:ℚ) (667834437,667834440) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (864309/33554432:ℚ) (30294684374,30294684378) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (32952267/33554432:ℚ) (9717060660204,9717060660209) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (33214411/33554432:ℚ) (9839865858513,9839865858517) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw257,pw207,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (63185/16777216:ℚ) (1438411149,1438411152) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (194257/16777216:ℚ) (8530384559,8530384563) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (16714031/16777216:ℚ) (9940374204241,9940374204245) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (16582959/16777216:ℚ) (9817105707671,9817105707676) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw257,pw104,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw291 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw291.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw291 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111111110 : Fin 3 → ℚ := ![(2078945/2097152:ℚ), (55893/65536:ℚ), (38347/32768:ℚ)]

private def mixed_001111111111110 : ℚ := (93125/2048:ℚ)

private def form_001111111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111111110 mixed_001111111111110

private theorem check_001111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111110) (cross:=mixed_001111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111110) (ps:=profiles) box_001111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt60 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap21Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_001111111111111 : RayRectangle := box_00111111111111.half false true

private def box_0011111111111110 : RayRectangle := box_001111111111111.half true false

private def pw292 := cornerPower qLo qHi (47387/16777216:ℚ) (911663165,911663168) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (309531/16777216:ℚ) (17850486965,17850486968) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (16598757/16777216:ℚ) (9831933056979,9831933056983) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw257,pw257,![pw292,pw293,pw294,pw294]⟩

private def pw295 := cornerPower qLo qHi (309759/33554432:ℚ) (5957110516,5957110520) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (571903/33554432:ℚ) (15743768691,15743768695) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (32982529/33554432:ℚ) (9731208262950,9731208262954) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (33244673/33554432:ℚ) (9854079159176,9854079159180) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw104,pw257,![pw295,pw296,pw297,pw298]⟩

private def gap22Cap : ℚ := 4*(pw290.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw290 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111111110 : Fin 3 → ℚ := ![(16362633/16777216:ℚ), (-2685/2048:ℚ), (3281/16384:ℚ)]

private def mixed_0011111111111110 : ℚ := (-87927/1024:ℚ)

private def form_0011111111111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111111111110 mixed_0011111111111110

private theorem check_0011111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111111110) (cross:=mixed_0011111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111111110) (ps:=profiles) box_0011111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt61 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_0011111111111111 : RayRectangle := box_001111111111111.half true true

private def box_00111111111111110 : RayRectangle := box_0011111111111111.half false false

private def pw299 := cornerPower qLo qHi (220605/33554432:ℚ) (3478552659,3478552662) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (613821/33554432:ℚ) (17611556740,17611556743) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (33071683/33554432:ℚ) (9772932242777,9772932242782) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (33202755/33554432:ℚ) (9834393348410,9834393348414) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw290,pw257,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (58835/8388608:ℚ) (3853940092,3853940096) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (91603/8388608:ℚ) (7774132586,7774132590) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (8329773/8388608:ℚ) (9889064085663,9889064085667) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (8297005/8388608:ℚ) (9827476851181,9827476851185) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw290,pw104,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw308 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw308.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111111111110 : Fin 3 → ℚ := ![(8216453/8388608:ℚ), (-21717/32768:ℚ), (66599/65536:ℚ)]

private def mixed_00111111111111110 : ℚ := (16861/512:ℚ)

private def form_00111111111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111111111110 mixed_00111111111111110

private theorem check_00111111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111111110) (cross:=mixed_00111111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111111110) (ps:=profiles) box_00111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt63 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap23Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_00111111111111111 : RayRectangle := box_0011111111111111.half false true

private def pw309 := cornerPower qLo qHi (90717/8388608:ℚ) (7655292495,7655292498) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (8297891/8388608:ℚ) (9829140213867,9829140213871) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw104,pw104,![pw309,pw309,pw310,pw310]⟩

private def gap24Cap : ℚ := 4*(pw307.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw307 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111111111111 : Fin 3 → ℚ := ![(4103587/4194304:ℚ), (-7749/8192:ℚ), (77963/131072:ℚ)]

private def mixed_00111111111111111 : ℚ := (-19187/256:ℚ)

private def form_00111111111111111 : CornerBilinear := cornerBilinearOf 0 shift_00111111111111111 mixed_00111111111111111

private theorem check_00111111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111111111) (cross:=mixed_00111111111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111111111) (ps:=profiles) box_00111111111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap24Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_0011111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111111 :=
  adaptiveCornerCheck_split box_0011111111111111 false check_00111111111111110 check_00111111111111111

private theorem check_001111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111111 :=
  adaptiveCornerCheck_split box_001111111111111 true check_0011111111111110 check_0011111111111111

private theorem check_00111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111 :=
  adaptiveCornerCheck_split box_00111111111111 false check_001111111111110 check_001111111111111

private theorem check_0011111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111 :=
  adaptiveCornerCheck_split box_0011111111111 true check_00111111111110 check_00111111111111

private theorem check_001111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111 :=
  adaptiveCornerCheck_split box_001111111111 false check_0011111111110 check_0011111111111

private theorem check_00111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111 :=
  adaptiveCornerCheck_split box_00111111111 true check_001111111110 check_001111111111

private theorem check_0011111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_split box_0011111111 false check_00111111110 check_00111111111

private theorem check_001111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 true check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 false check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw311 := cornerPower qLo qHi (4394903/33554432:ℚ) (398835821387,398835821399) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (12382313/33554432:ℚ) (2059650231612,2059650231637) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (54726551/33554432:ℚ) (21713128867889,21713128868005) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw311,pw312,pw313,pw311]⟩

private def pw314 := cornerPower qLo qHi (396883/16777216:ℚ) (26470369178,26470369182) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (24768941/16777216:ℚ) (18541971567798,18541971567878) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (7991725/16777216:ℚ) (3086855389973,3086855390001) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw314,pw314,pw315,pw316]⟩

private def gap25Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw317 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw318 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private def pw319 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(15005867/16777216:ℚ), (1753075/8388608:ℚ), (2088761/4194304:ℚ)]

private def mixed_0100 : ℚ := (90429/262144:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 0 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt69 pt21 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw317,pw60,pw318,pw319] (by decide +kernel) (gx:=gap9Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def box_01010 : RayRectangle := box_0101.half true false

private def box_010100 : RayRectangle := box_01010.half false false

private def pw320 := cornerPower qLo qHi (1581787/33554432:ℚ) (78956111470,78956111476) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (6806821/33554432:ℚ) (797864541416,797864541432) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (43524827/33554432:ℚ) (15103597894165,15103597894210) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (18359003/33554432:ℚ) (3845006293589,3845006293617) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw30,pw65,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower qLo qHi (691933/33554432:ℚ) (21293700582,21293700586) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (41251107/33554432:ℚ) (13872300783232,13872300783266) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (24473891/33554432:ℚ) (6064372225250,6064372225273) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw324,pw324,pw325,pw326]⟩

private def gap26Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw327 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_010100 : Fin 3 → ℚ := ![(7732123/8388608:ℚ), (1105727/4194304:ℚ), (2541621/4194304:ℚ)]

private def mixed_010100 : ℚ := (814857/1048576:ℚ)

private def form_010100 : CornerBilinear := cornerBilinearOf 0 shift_010100 mixed_010100

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010100) (cross:=mixed_010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010100) (ps:=profiles) box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt71 pt34 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw222,pw85,pw327,pw47] (by decide +kernel) (gx:=gap6Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_010101 : RayRectangle := box_01010.half false true

private def box_0101010 : RayRectangle := box_010101.half true false

private def box_01010100 : RayRectangle := box_0101010.half false false

private def pw328 := cornerPower qLo qHi (186601/16777216:ℚ) (8003701231,8003701235) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (1910551/16777216:ℚ) (319514656525,319514656535) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (19060969/16777216:ℚ) (12241839238108,12241839238127) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (12769513/16777216:ℚ) (6487983408934,6487983408956) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw65,pw17,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (638337/33554432:ℚ) (18739380331,18739380335) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (37110399/33554432:ℚ) (11731008381200,11731008381215) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (28721791/33554432:ℚ) (7815453975729,7815453975744) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw332,pw332,pw333,pw334]⟩

private def gap27Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010100 : Fin 3 → ℚ := ![(15876605/16777216:ℚ), (759043/2097152:ℚ), (1347887/2097152:ℚ)]

private def mixed_01010100 : ℚ := (163285/131072:ℚ)

private def form_01010100 : CornerBilinear := cornerBilinearOf 0 shift_01010100 mixed_01010100

private theorem check_01010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010100) (cross:=mixed_01010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010100) (ps:=profiles) box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt73 pt44 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw162,pw168,pw182] (by decide +kernel) (gx:=gap10Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_01010101 : RayRectangle := box_0101010.half false true

private def box_010101010 : RayRectangle := box_01010101.half true false

private def box_0101010100 : RayRectangle := box_010101010.half false false

private def pw335 := cornerPower qLo qHi (365/33554432:ℚ) (135863,135866) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (2097517/33554432:ℚ) (123490848113,123490848120) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (35651219/33554432:ℚ) (11008377989434,11008377989444) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (29359763/33554432:ℚ) (8092382110097,8092382110112) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw335,pw336,pw337,pw338]⟩

private def pw339 := cornerPower qLo qHi (305467/16777216:ℚ) (17480450444,17480450447) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (17520325/16777216:ℚ) (10711063144105,10711063144113) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (15423173/16777216:ℚ) (8751362981761,8751362981772) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw339,pw339,pw340,pw341]⟩

private def gap28Cap : ℚ := 4*(pw160.cert.values.hi)

private theorem gap28 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_uniform pw160 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010100 : Fin 3 → ℚ := ![(4086071/4194304:ℚ), (613361/1048576:ℚ), (260005/1048576:ℚ)]

private def mixed_0101010100 : ℚ := (-87677/32768:ℚ)

private def form_0101010100 : CornerBilinear := cornerBilinearOf 0 shift_0101010100 mixed_0101010100

private theorem check_0101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010100) (cross:=mixed_0101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010100) (ps:=profiles) box_0101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt75 pt50 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw101,pw29,pw48] (by decide +kernel) (gx:=gap13Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_0101010101 : RayRectangle := box_010101010.half false true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def box_010101010100 : RayRectangle := box_01010101010.half true false

private def box_0101010101000 : RayRectangle := box_010101010100.half true false

private def pw342 := cornerPower qLo qHi (54145/33554432:ℚ) (375388637,375388640) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (1627009/33554432:ℚ) (82563631819,82563631825) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (34024575/33554432:ℚ) (10222983014513,10222983014517) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (31403135/33554432:ℚ) (9003051112720,9003051112729) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw15,pw207,![pw342,pw343,pw344,pw345]⟩

private def pw346 := cornerPower qLo qHi (362347/33554432:ℚ) (7637878943,7637878946) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (886635/33554432:ℚ) (31544323399,31544323403) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (33716373/33554432:ℚ) (10076601648687,10076601648690) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (32143509/33554432:ℚ) (9341787389941,9341787389949) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw160,pw207,![pw346,pw347,pw348,pw349]⟩

private def gap29Cap : ℚ := 4*(pw257.cert.values.hi)

private theorem gap29 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_uniform pw257 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101000 : Fin 3 → ℚ := ![(16572949/16777216:ℚ), (421013/524288:ℚ), (-102069/131072:ℚ)]

private def mixed_0101010101000 : ℚ := (-204927/8192:ℚ)

private def form_0101010101000 : CornerBilinear := cornerBilinearOf 0 shift_0101010101000 mixed_0101010101000

private theorem check_0101010101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101000) (cross:=mixed_0101010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101000) (ps:=profiles) box_0101010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt77 pt56 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw161,pw21,pw48] (by decide +kernel) (gx:=gap17Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_0101010101001 : RayRectangle := box_010101010100.half true true

private def pw350 := cornerPower qLo qHi (187833/33554432:ℚ) (2695872339,2695872342) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (1236409/33554432:ℚ) (53433940221,53433940226) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (34415175/33554432:ℚ) (10409616529323,10409616529329) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (31269447/33554432:ℚ) (8942379335804,8942379335814) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw15,pw160,![pw350,pw351,pw352,pw353]⟩

private def pw354 := cornerPower qLo qHi (597085/33554432:ℚ) (16856575492,16856575496) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (34005923/33554432:ℚ) (10214102059206,10214102059210) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (31908771/33554432:ℚ) (9233890351027,9233890351035) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw160,pw160,![pw354,pw354,pw355,pw356]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw258.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101001 : Fin 3 → ℚ := ![(16442455/16777216:ℚ), (19821/32768:ℚ), (-18411/65536:ℚ)]

private def mixed_0101010101001 : ℚ := (-50525/4096:ℚ)

private def form_0101010101001 : CornerBilinear := cornerBilinearOf 0 shift_0101010101001 mixed_0101010101001

private theorem check_0101010101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101001) (cross:=mixed_0101010101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101001) (ps:=profiles) box_0101010101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt79 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw161,pw21,pw48] (by decide +kernel) (gx:=gap17Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010100 :=
  adaptiveCornerCheck_split box_010101010100 true check_0101010101000 check_0101010101001

private def box_010101010101 : RayRectangle := box_01010101010.half true true

private def pw357 := cornerPower qLo qHi (151447/4194304:ℚ) (51742964823,51742964828) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (20375/4194304:ℚ) (2153230542,2153230545) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (4305001/4194304:ℚ) (10421524138342,10421524138347) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (3911785/4194304:ℚ) (8953637871833,8953637871842) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw160,pw15,![pw357,pw358,pw359,pw360]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw208.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw208 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010101 : Fin 3 → ℚ := ![(2072095/2097152:ℚ), (153213/262144:ℚ), (-281593/524288:ℚ)]

private def mixed_010101010101 : ℚ := (-95695/8192:ℚ)

private def form_010101010101 : CornerBilinear := cornerBilinearOf 0 shift_010101010101 mixed_010101010101

private theorem check_010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010101) (cross:=mixed_010101010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010101) (ps:=profiles) box_010101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt76 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw161,pw29,pw48] (by decide +kernel) (gx:=gap17Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_01010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010 :=
  adaptiveCornerCheck_split box_01010101010 true check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def box_010101010110 : RayRectangle := box_01010101011.half true false

private def box_0101010101100 : RayRectangle := box_010101010110.half false false

private def box_01010101011000 : RayRectangle := box_0101010101100.half true false

private def box_010101010110000 : RayRectangle := box_01010101011000.half true false

private def pw361 := cornerPower qLo qHi (131467/16777216:ℚ) (4594333188,4594333191) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (524683/16777216:ℚ) (41201414737,41201414741) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (16776821/16777216:ℚ) (9999626841617,9999626841620) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (16121461/16777216:ℚ) (9387621771346,9387621771353) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw160,pw257,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (369537/33554432:ℚ) (7879481966,7879481969) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (631681/33554432:ℚ) (18430628826,18430628830) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (33447039/33554432:ℚ) (9949319818820,9949319818823) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (32660607/33554432:ℚ) (9581098405469,9581098405475) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw207,pw257,![pw365,pw366,pw367,pw368]⟩

private def gap32Cap : ℚ := 4*(pw290.cert.values.hi)

private theorem gap32 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_uniform pw290 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010110000 : Fin 3 → ℚ := ![(2083005/2097152:ℚ), (64013/65536:ℚ), (-57973/32768:ℚ)]

private def mixed_010101010110000 : ℚ := (-100511/2048:ℚ)

private def form_010101010110000 : CornerBilinear := cornerBilinearOf 0 shift_010101010110000 mixed_010101010110000

private theorem check_010101010110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110000) (cross:=mixed_010101010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110000) (ps:=profiles) box_010101010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt82 pt60 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw161,pw22,pw22] (by decide +kernel) (gx:=gap19Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_010101010110001 : RayRectangle := box_01010101011000.half true true

private def pw369 := cornerPower qLo qHi (590123/33554432:ℚ) (16546119408,16546119412) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (33488597/33554432:ℚ) (9968920317259,9968920317263) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (32440021/33554432:ℚ) (9478738840007,9478738840013) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw207,pw207,![pw369,pw369,pw370,pw371]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw291.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw291 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010110001 : Fin 3 → ℚ := ![(16642835/16777216:ℚ), (138357/131072:ℚ), (-210687/131072:ℚ)]

private def mixed_010101010110001 : ℚ := (-121173/2048:ℚ)

private def form_010101010110001 : CornerBilinear := cornerBilinearOf 0 shift_010101010110001 mixed_010101010110001

private theorem check_010101010110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110001) (cross:=mixed_010101010110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110001) (ps:=profiles) box_010101010110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt78 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw161,pw21,pw22] (by decide +kernel) (gx:=gap19Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_01010101011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011000 :=
  adaptiveCornerCheck_split box_01010101011000 true check_010101010110000 check_010101010110001

private def box_01010101011001 : RayRectangle := box_0101010101100.half true true

private def pw372 := cornerPower qLo qHi (218101/8388608:ℚ) (30745625414,30745625418) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (87029/8388608:ℚ) (7167923092,7167923095) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (8432651/8388608:ℚ) (10083343532411,10083343532415) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (8039435/8388608:ℚ) (9348343516580,9348343516587) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw207,pw160,![pw372,pw373,pw374,pw375]⟩

private def shift_01010101011001 : Fin 3 → ℚ := ![(16289141/16777216:ℚ), (81911/262144:ℚ), (-2115/8192:ℚ)]

private def mixed_01010101011001 : ℚ := (-47543/4096:ℚ)

private def form_01010101011001 : CornerBilinear := cornerBilinearOf 0 shift_01010101011001 mixed_01010101011001

private theorem check_01010101011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101011001) (cross:=mixed_01010101011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101011001) (ps:=profiles) box_01010101011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt80 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw21,pw48] (by decide +kernel) (gx:=gap19Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_0101010101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101100 :=
  adaptiveCornerCheck_split box_0101010101100 true check_01010101011000 check_01010101011001

private def box_0101010101101 : RayRectangle := box_010101010110.half false true

private def box_01010101011010 : RayRectangle := box_0101010101101.half true false

private def box_010101010110100 : RayRectangle := box_01010101011010.half false false

private def box_0101010101101000 : RayRectangle := box_010101010110100.half true false

private def box_01010101011010000 : RayRectangle := box_0101010101101000.half true false

private def pw376 := cornerPower qLo qHi (238259/33554432:ℚ) (3929978370,3929978373) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (631475/33554432:ℚ) (18421103340,18421103344) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (33447245/33554432:ℚ) (9949416941958,9949416941962) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (32791885/33554432:ℚ) (9642208361725,9642208361731) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw207,pw290,![pw376,pw377,pw378,pw379]⟩

private def pw380 := cornerPower qLo qHi (60443/8388608:ℚ) (4022214923,4022214926) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (93211/8388608:ℚ) (7991535813,7991535817) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (8360933/8388608:ℚ) (9947760710311,9947760710314) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (8262629/8388608:ℚ) (9763020144971,9763020144975) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw257,pw290,![pw380,pw381,pw382,pw383]⟩

private def gap34Cap : ℚ := 4*(pw307.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw307 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101011010000 : Fin 3 → ℚ := ![(2078945/2097152:ℚ), (55893/65536:ℚ), (-34093/65536:ℚ)]

private def mixed_01010101011010000 : ℚ := (15773/512:ℚ)

private def form_01010101011010000 : CornerBilinear := cornerBilinearOf 0 shift_01010101011010000 mixed_01010101011010000

private theorem check_01010101011010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101011010000) (cross:=mixed_01010101011010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101011010000) (ps:=profiles) box_01010101011010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt86 pt63 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap21Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_01010101011010001 : RayRectangle := box_0101010101101000.half true true

private def pw384 := cornerPower qLo qHi (373055/33554432:ℚ) (7998705108,7998705111) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (33443521/33554432:ℚ) (9947661235931,9947661235934) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (32919233/33554432:ℚ) (9701625810761,9701625810766) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw257,pw257,![pw384,pw384,pw385,pw386]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw308.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw308 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101011010001 : Fin 3 → ℚ := ![(16663219/16777216:ℚ), (31891/32768:ℚ), (-8219/8192:ℚ)]

private def mixed_01010101011010001 : ℚ := (-5/512:ℚ)

private def form_01010101011010001 : CornerBilinear := cornerBilinearOf 0 shift_01010101011010001 mixed_01010101011010001

private theorem check_01010101011010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101011010001) (cross:=mixed_01010101011010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101011010001) (ps:=profiles) box_01010101011010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt83 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap21Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_0101010101101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101101000 :=
  adaptiveCornerCheck_split box_0101010101101000 true check_01010101011010000 check_01010101011010001

private def box_0101010101101001 : RayRectangle := box_010101010110100.half true true

private def pw387 := cornerPower qLo qHi (631881/33554432:ℚ) (18439878609,18439878612) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (369737/33554432:ℚ) (7886242133,7886242137) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (33446839/33554432:ℚ) (9949225524845,9949225524848) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (32660407/33554432:ℚ) (9581005414824,9581005414830) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw257,pw207,![pw387,pw388,pw389,pw390]⟩

private def shift_0101010101101001 : Fin 3 → ℚ := ![(16697709/16777216:ℚ), (82897/65536:ℚ), (-82997/65536:ℚ)]

private def mixed_0101010101101001 : ℚ := (-1195/32:ℚ)

private def form_0101010101101001 : CornerBilinear := cornerBilinearOf 0 shift_0101010101101001 mixed_0101010101101001

private theorem check_0101010101101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101101001) (cross:=mixed_0101010101101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101101001) (ps:=profiles) box_0101010101101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap21Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_010101010110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110100 :=
  adaptiveCornerCheck_split box_010101010110100 true check_0101010101101000 check_0101010101101001

private def box_010101010110101 : RayRectangle := box_01010101011010.half false true

private def box_0101010101101010 : RayRectangle := box_010101010110101.half true false

private def box_01010101011010100 : RayRectangle := box_0101010101101010.half false false

private def box_010101010110101000 : RayRectangle := box_01010101011010100.half true false

private def pw391 := cornerPower qLo qHi (252509/33554432:ℚ) (4308983952,4308983955) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (33432995/33554432:ℚ) (9942699297547,9942699297550) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (33170851/33554432:ℚ) (9819420118454,9819420118458) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw290,pw290,![pw391,pw391,pw392,pw393]⟩

private def shift_010101010110101000 : Fin 3 → ℚ := ![(8216453/8388608:ℚ), (-21717/32768:ℚ), (18325/8192:ℚ)]

private def mixed_010101010110101000 : ℚ := (98233/256:ℚ)

private def form_010101010110101000 : CornerBilinear := cornerBilinearOf 0 shift_010101010110101000 mixed_010101010110101000

private theorem check_010101010110101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110101000) (cross:=mixed_010101010110101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110101000) (ps:=profiles) box_010101010110101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt87 pt67 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap23Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_010101010110101001 : RayRectangle := box_01010101011010100.half true true

private def pw394 := cornerPower qLo qHi (375157/33554432:ℚ) (8070255677,8070255681) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (244085/33554432:ℚ) (4083374688,4083374691) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (33441419/33554432:ℚ) (9946670283717,9946670283721) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (33048203/33554432:ℚ) (9761937236687,9761937236692) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw290,pw257,![pw394,pw395,pw396,pw397]⟩

private def shift_010101010110101001 : Fin 3 → ℚ := ![(16627983/16777216:ℚ), (11541/16384:ℚ), (-48477/65536:ℚ)]

private def mixed_010101010110101001 : ℚ := (8635/256:ℚ)

private def form_010101010110101001 : CornerBilinear := cornerBilinearOf 0 shift_010101010110101001 mixed_010101010110101001

private theorem check_010101010110101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110101001) (cross:=mixed_010101010110101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110101001) (ps:=profiles) box_010101010110101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt88 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap23Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_01010101011010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011010100 :=
  adaptiveCornerCheck_split box_01010101011010100 true check_010101010110101000 check_010101010110101001

private def box_01010101011010101 : RayRectangle := box_0101010101101010.half false true

private def box_010101010110101010 : RayRectangle := box_01010101011010101.half true false

private def box_0101010101101010100 : RayRectangle := box_010101010110101010.half false false

private def pw398 := cornerPower qLo qHi (298777/33554432:ℚ) (5625855362,5625855365) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (364313/33554432:ℚ) (7703665739,7703665742) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (33255655/33554432:ℚ) (9859239000766,9859239000770) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (33190119/33554432:ℚ) (9828461996164,9828461996168) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw307,pw104,![pw398,pw399,pw400,pw401]⟩

private def pw402 := cornerPower qLo qHi (306077/33554432:ℚ) (5845269917,5845269920) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (240541/33554432:ℚ) (3989804206,3989804210) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (33379427/33554432:ℚ) (9917461594284,9917461594288) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (33182819/33554432:ℚ) (9825035970081,9825035970085) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw307,pw290,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw407 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (-1/256:ℚ) (-1/512:ℚ) pw407.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((-1/512:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw407 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101101010100 : Fin 3 → ℚ := ![(8207501/8388608:ℚ), (-30669/32768:ℚ), (68105/65536:ℚ)]

private def mixed_0101010101101010100 : ℚ := (9869/128:ℚ)

private def form_0101010101101010100 : CornerBilinear := cornerBilinearOf 0 shift_0101010101101010100 mixed_0101010101101010100

private theorem check_0101010101101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101101010100) (cross:=mixed_0101010101101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101101010100) (ps:=profiles) box_0101010101101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt90 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap36Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_0101010101101010101 : RayRectangle := box_010101010110101010.half false true

private def pw408 := cornerPower qLo qHi (369927/33554432:ℚ) (7892666274,7892666278) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (238855/33554432:ℚ) (3945571153,3945571156) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (33315577/33554432:ℚ) (9887410628478,9887410628481) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (33184505/33554432:ℚ) (9825827202160,9825827202164) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw104,pw290,![pw408,pw409,pw410,pw411]⟩

private def gap37Cap : ℚ := 4*(pw406.cert.values.hi)

private theorem gap37 : MomentBlendGap criticalQ ((-1/512:ℚ):ℝ) ((0:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_uniform pw406 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101101010101 : Fin 3 → ℚ := ![(4103587/4194304:ℚ), (-31323/32768:ℚ), (58477/65536:ℚ)]

private def mixed_0101010101101010101 : ℚ := (241/128:ℚ)

private def form_0101010101101010101 : CornerBilinear := cornerBilinearOf 0 shift_0101010101101010101 mixed_0101010101101010101

private theorem check_0101010101101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101101010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101101010101) (cross:=mixed_0101010101101010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101101010101) (ps:=profiles) box_0101010101101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt93 pt68 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap37Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_010101010110101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110101010 :=
  adaptiveCornerCheck_split box_010101010110101010 false check_0101010101101010100 check_0101010101101010101

private def box_010101010110101011 : RayRectangle := box_01010101011010101.half true true

private def pw412 := cornerPower qLo qHi (384909/33554432:ℚ) (8405270984,8405270988) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (122765/33554432:ℚ) (1373918544,1373918547) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (33431667/33554432:ℚ) (9942073345531,9942073345534) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (33169523/33554432:ℚ) (9818797042187,9818797042191) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw104,pw257,![pw412,pw413,pw414,pw415]⟩

private def shift_010101010110101011 : Fin 3 → ℚ := ![(16422271/16777216:ℚ), (-39887/16384:ℚ), (25277/32768:ℚ)]

private def mixed_010101010110101011 : ℚ := (53833/128:ℚ)

private def form_010101010110101011 : CornerBilinear := cornerBilinearOf 0 shift_010101010110101011 mixed_010101010110101011

private theorem check_010101010110101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110101011) (cross:=mixed_010101010110101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110101011) (ps:=profiles) box_010101010110101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt91 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap24Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_01010101011010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011010101 :=
  adaptiveCornerCheck_split box_01010101011010101 true check_010101010110101010 check_010101010110101011

private theorem check_0101010101101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101101010 :=
  adaptiveCornerCheck_split box_0101010101101010 false check_01010101011010100 check_01010101011010101

private def box_0101010101101011 : RayRectangle := box_010101010110101.half true true

private def box_01010101011010110 : RayRectangle := box_0101010101101011.half false false

private def pw416 := cornerPower qLo qHi (630467/33554432:ℚ) (18374519408,18374519412) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (237251/33554432:ℚ) (3903658586,3903658589) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (33448253/33554432:ℚ) (9949892190323,9949892190326) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (32792893/33554432:ℚ) (9642678140681,9642678140686) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw290,pw207,![pw416,pw417,pw418,pw419]⟩

private def shift_01010101011010110 : Fin 3 → ℚ := ![(16651751/16777216:ℚ), (29959/32768:ℚ), (-60361/65536:ℚ)]

private def mixed_01010101011010110 : ℚ := (879/128:ℚ)

private def form_01010101011010110 : CornerBilinear := cornerBilinearOf 0 shift_01010101011010110 mixed_01010101011010110

private theorem check_01010101011010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101011010110) (cross:=mixed_01010101011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101011010110) (ps:=profiles) box_01010101011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt89 pt91 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap23Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_01010101011010111 : RayRectangle := box_0101010101101011.half false true

private def pw420 := cornerPower qLo qHi (651435/33554432:ℚ) (19352465021,19352465025) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (127147/33554432:ℚ) (1452454111,1452454114) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (33427285/33554432:ℚ) (9940007995596,9940007995599) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (32902997/33554432:ℚ) (9694043000504,9694043000509) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw104,pw207,![pw420,pw421,pw422,pw423]⟩

private def shift_01010101011010111 : Fin 3 → ℚ := ![(16658833/16777216:ℚ), (8375/8192:ℚ), (-67727/65536:ℚ)]

private def mixed_01010101011010111 : ℚ := (-701/32:ℚ)

private def form_01010101011010111 : CornerBilinear := cornerBilinearOf 0 shift_01010101011010111 mixed_01010101011010111

private theorem check_01010101011010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101011010111) (cross:=mixed_01010101011010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101011010111) (ps:=profiles) box_01010101011010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt96 pt95 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap24Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_0101010101101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101101011 :=
  adaptiveCornerCheck_split box_0101010101101011 false check_01010101011010110 check_01010101011010111

private theorem check_010101010110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110101 :=
  adaptiveCornerCheck_split box_010101010110101 true check_0101010101101010 check_0101010101101011

private theorem check_01010101011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011010 :=
  adaptiveCornerCheck_split box_01010101011010 false check_010101010110100 check_010101010110101

private def box_01010101011011 : RayRectangle := box_0101010101101.half true true

private def box_010101010110110 : RayRectangle := box_01010101011011.half false false

private def pw424 := cornerPower qLo qHi (257291/8388608:ℚ) (39951329594,39951329598) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (60683/8388608:ℚ) (4047557647,4047557650) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (8393461/8388608:ℚ) (10009170918967,10009170918970) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (8065781/8388608:ℚ) (9396946025913,9396946025920) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw257,pw160,![pw424,pw425,pw426,pw427]⟩

private def shift_010101010110110 : Fin 3 → ℚ := ![(8307931/8388608:ℚ), (51079/32768:ℚ), (-250141/262144:ℚ)]

private def mixed_010101010110110 : ℚ := (-57501/1024:ℚ)

private def form_010101010110110 : CornerBilinear := cornerBilinearOf 0 shift_010101010110110 mixed_010101010110110

private theorem check_010101010110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110110) (cross:=mixed_010101010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110110) (ps:=profiles) box_010101010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt85 pt89 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw21,pw22] (by decide +kernel) (gx:=gap21Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_010101010110111 : RayRectangle := box_01010101011011.half false true

private def pw428 := cornerPower qLo qHi (1137533/33554432:ℚ) (46821409643,46821409648) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (88957/33554432:ℚ) (824581418,824581421) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (33465475/33554432:ℚ) (9958013253791,9958013253794) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (32416899/33554432:ℚ) (9468032938000,9468032938007) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw104,pw160,![pw428,pw429,pw430,pw431]⟩

private def shift_010101010110111 : Fin 3 → ℚ := ![(16611879/16777216:ℚ), (200333/131072:ℚ), (-111977/131072:ℚ)]

private def mixed_010101010110111 : ℚ := (-88815/2048:ℚ)

private def form_010101010110111 : CornerBilinear := cornerBilinearOf 0 shift_010101010110111 mixed_010101010110111

private theorem check_010101010110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110111) (cross:=mixed_010101010110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110111) (ps:=profiles) box_010101010110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt98 pt97 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw208,pw21,pw22] (by decide +kernel) (gx:=gap22Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_01010101011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011011 :=
  adaptiveCornerCheck_split box_01010101011011 false check_010101010110110 check_010101010110111

private theorem check_0101010101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101101 :=
  adaptiveCornerCheck_split box_0101010101101 true check_01010101011010 check_01010101011011

private theorem check_010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110 :=
  adaptiveCornerCheck_split box_010101010110 false check_0101010101100 check_0101010101101

private def box_010101010111 : RayRectangle := box_01010101011.half true true

private def box_0101010101110 : RayRectangle := box_010101010111.half false false

private def pw432 := cornerPower qLo qHi (1602225/33554432:ℚ) (80579155776,80579155782) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (29361/33554432:ℚ) (142304252,142304255) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (34049359/33554432:ℚ) (10234788064442,10234788064446) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (31427919/33554432:ℚ) (9014315493636,9014315493645) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw207,pw15,![pw432,pw433,pw434,pw435]⟩

private def shift_0101010101110 : Fin 3 → ℚ := ![(4118661/4194304:ℚ), (102155/262144:ℚ), (-320863/524288:ℚ)]

private def mixed_0101010101110 : ℚ := (-57665/4096:ℚ)

private def form_0101010101110 : CornerBilinear := cornerBilinearOf 0 shift_0101010101110 mixed_0101010101110

private theorem check_0101010101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101110) (cross:=mixed_0101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101110) (ps:=profiles) box_0101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt81 pt85 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw208,pw21,pw48] (by decide +kernel) (gx:=gap19Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_0101010101111 : RayRectangle := box_010101010111.half false true

private def pw436 := cornerPower qLo qHi (518441/8388608:ℚ) (121281706102,121281706109) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (5847/8388608:ℚ) (99233619,99233622) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (8394455/8388608:ℚ) (10011049705535,10011049705538) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (7870167/8388608:ℚ) (9038307327549,9038307327559) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw104,pw15,![pw436,pw437,pw438,pw439]⟩

private def shift_0101010101111 : Fin 3 → ℚ := ![(8287957/8388608:ℚ), (203425/262144:ℚ), (-411943/524288:ℚ)]

private def mixed_0101010101111 : ℚ := (-103205/4096:ℚ)

private def form_0101010101111 : CornerBilinear := cornerBilinearOf 0 shift_0101010101111 mixed_0101010101111

private theorem check_0101010101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101111) (cross:=mixed_0101010101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101111) (ps:=profiles) box_0101010101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt100 pt99 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw208,pw21,pw48] (by decide +kernel) (gx:=gap20Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010111 :=
  adaptiveCornerCheck_split box_010101010111 false check_0101010101110 check_0101010101111

private theorem check_01010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011 :=
  adaptiveCornerCheck_split box_01010101011 true check_010101010110 check_010101010111

private theorem check_0101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101 :=
  adaptiveCornerCheck_split box_0101010101 false check_01010101010 check_01010101011

private theorem check_010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010 :=
  adaptiveCornerCheck_split box_010101010 false check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half true true

private def box_0101010110 : RayRectangle := box_010101011.half false false

private def pw440 := cornerPower qLo qHi (1042611/16777216:ℚ) (122345517171,122345517178) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (5965/16777216:ℚ) (34142148,34142151) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (17831757/16777216:ℚ) (11014395824434,11014395824444) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (14686029/16777216:ℚ) (8097753968389,8097753968403) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw440,pw441,pw442,pw443]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw161.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010110 : Fin 3 → ℚ := ![(17866317/16777216:ℚ), (1274323/1048576:ℚ), (-315507/262144:ℚ)]

private def mixed_0101010110 : ℚ := (-209079/16384:ℚ)

private def form_0101010110 : CornerBilinear := cornerBilinearOf 0 shift_0101010110 mixed_0101010110

private theorem check_0101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010110) (cross:=mixed_0101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010110) (ps:=profiles) box_0101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt74 pt76 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw209,pw93,pw19] (by decide +kernel) (gx:=gap13Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_0101010111 : RayRectangle := box_010101011.half false true

private def pw444 := cornerPower qLo qHi (3615137/33554432:ℚ) (292651296021,292651296031) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (579167/33554432:ℚ) (16061887046,16061887050) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (34133599/33554432:ℚ) (10274950616742,10274950616747) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (29939295/33554432:ℚ) (8347014463181,8347014463194) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw104,pw17,![pw444,pw445,pw446,pw447]⟩

private def shift_0101010111 : Fin 3 → ℚ := ![(16244825/16777216:ℚ), (-347169/1048576:ℚ), (-492797/1048576:ℚ)]

private def mixed_0101010111 : ℚ := (-67085/65536:ℚ)

private def form_0101010111 : CornerBilinear := cornerBilinearOf 0 shift_0101010111 mixed_0101010111

private theorem check_0101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010111) (cross:=mixed_0101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010111) (ps:=profiles) box_0101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt102 pt101 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw208,pw20,pw48] (by decide +kernel) (gx:=gap14Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101011 :=
  adaptiveCornerCheck_split box_010101011 false check_0101010110 check_0101010111

private theorem check_01010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_split box_01010101 true check_010101010 check_010101011

private theorem check_0101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 false check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half true true

private def pw448 := cornerPower qLo qHi (6267301/33554432:ℚ) (699981275881,699981275897) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (2121307/33554432:ℚ) (125718148444,125718148450) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (35675739/33554432:ℚ) (11020380601035,11020380601045) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (27287131/33554432:ℚ) (7205813576408,7205813576426) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw104,pw65,![pw448,pw449,pw450,pw451]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw101.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw452 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0101011 : Fin 3 → ℚ := ![(15814243/16777216:ℚ), (896497/2097152:ℚ), (-138753/524288:ℚ)]

private def mixed_0101011 : ℚ := (-1587029/524288:ℚ)

private def form_0101011 : CornerBilinear := cornerBilinearOf 0 shift_0101011 mixed_0101011

private theorem check_0101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101011) (cross:=mixed_0101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101011) (ps:=profiles) box_0101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt72 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw167,pw101,pw452,pw182] (by decide +kernel) (gx:=gap12Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 true check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 false check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half true true

private def pw453 := cornerPower qLo qHi (11176317/33554432:ℚ) (1750885650633,1750885650656) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (5600899/33554432:ℚ) (585738940063,585738940077) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (39155331/33554432:ℚ) (12771958059669,12771958059693) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (22378115/33554432:ℚ) (5262150543481,5262150543507) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw104,pw30,![pw453,pw454,pw455,pw456]⟩

private def gap40Cap : ℚ := 4*(pw65.cert.values.hi)

private theorem gap40 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw73.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw457 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_01011 : Fin 3 → ℚ := ![(15418931/16777216:ℚ), (3072983/8388608:ℚ), (-89339/524288:ℚ)]

private def mixed_01011 : ℚ := (-2533463/2097152:ℚ)

private def form_01011 : CornerBilinear := cornerBilinearOf 0 shift_01011 mixed_01011

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011) (cross:=mixed_01011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011) (ps:=profiles) box_01011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt70 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw317,pw162,pw457,pw61] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 true check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def pw458 := cornerPower qLo qHi (930629/33554432:ℚ) (34060866278,34060866282) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (66178235/33554432:ℚ) (29343297811465,29343297811680) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw458,pw458,pw459,pw458]⟩

private def pw460 := cornerPower qLo qHi (20557363/33554432:ℚ) (4599893083964,4599893083991) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (12997069/33554432:ℚ) (2224061877086,2224061877112) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (46551501/33554432:ℚ) (16801806812958,16801806813020) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw104,pw0,![pw460,pw461,pw462,pw461]⟩

private def gap42Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap42 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw38.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw463 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_011 : Fin 3 → ℚ := ![(14981945/16777216:ℚ), (2630755/8388608:ℚ), (-496219/4194304:ℚ)]

private def mixed_011 : ℚ := (-2027757/4194304:ℚ)

private def form_011 : CornerBilinear := cornerBilinearOf 0 shift_011 mixed_011

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011) (cross:=mixed_011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011) (ps:=profiles) box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt106 pt105 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw112,pw463,pw60] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half true false

private def pw464 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw464,pw464,pw464,pw465]⟩

private def pw466 := cornerPower qLo qHi (1225579/4194304:ℚ) (1422738439457,1422738439479) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (871573/4194304:ℚ) (828878951527,828878951544) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (7163029/4194304:ℚ) (23356277117840,23356277117976) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw466,pw467,pw467,pw468]⟩

private def gap44Cap : ℚ := 4*(pw30.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100 : Fin 3 → ℚ := ![(15005831/16777216:ℚ), (-884921/16777216:ℚ), (746797/8388608:ℚ)]

private def mixed_100 : ℚ := (-1987079/8388608:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 0 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw59,pw60,pw463] (by decide +kernel) (gx:=gap44Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def box_10100 : RayRectangle := box_1010.half true false

private def pw469 := cornerPower qLo qHi (92219/8388608:ℚ) (7857154838,7857154841) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (4102085/8388608:ℚ) (3217922178851,3217922178878) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (12490693/8388608:ℚ) (18794668990985,18794668991067) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw469,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (2812075/16777216:ℚ) (589597574819,589597574833) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (1382229/16777216:ℚ) (191284121258,191284121266) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (9770837/16777216:ℚ) (4244921096565,4244921096592) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (22353749/16777216:ℚ) (15759216722953,15759216723004) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw30,pw65,![pw472,pw473,pw474,pw475]⟩

private def shift_10100 : Fin 3 → ℚ := ![(7772509/8388608:ℚ), (-629309/4194304:ℚ), (40187/262144:ℚ)]

private def mixed_10100 : ℚ := (-851981/1048576:ℚ)

private def form_10100 : CornerBilinear := cornerBilinearOf 0 shift_10100 mixed_10100

private theorem check_10100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100) (cross:=mixed_10100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100) (ps:=profiles) box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt37 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw167,pw317,pw61,pw457] (by decide +kernel) (gx:=gap25Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_10101 : RayRectangle := box_1010.half true true

private def box_101010 : RayRectangle := box_10101.half false false

private def box_1010100 : RayRectangle := box_101010.half true false

private def pw476 := cornerPower qLo qHi (203107/16777216:ℚ) (9154503683,9154503687) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (12379805/16777216:ℚ) (6176967187804,6176967187827) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (20768413/16777216:ℚ) (14024898865814,14024898865849) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw476,pw476,pw477,pw478]⟩

private def pw479 := cornerPower qLo qHi (1638027/16777216:ℚ) (250354687924,250354687933) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (459125/16777216:ℚ) (33345567305,33345567309) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (13042037/16777216:ℚ) (6708811194249,6708811194270) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (19333493/16777216:ℚ) (12520409150113,12520409150135) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw65,pw17,![pw479,pw480,pw481,pw482]⟩

private def shift_1010100 : Fin 3 → ℚ := ![(3980541/4194304:ℚ), (-548269/2097152:ℚ), (510069/2097152:ℚ)]

private def mixed_1010100 : ℚ := (-1282757/524288:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 0 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt47 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw167,pw182,pw452] (by decide +kernel) (gx:=gap26Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half true true

private def box_10101010 : RayRectangle := box_1010101.half false false

private def box_101010100 : RayRectangle := box_10101010.half true false

private def pw483 := cornerPower qLo qHi (210045/16777216:ℚ) (9655068852,9655068855) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (14470019/16777216:ℚ) (7909789026985,7909789027001) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (18664323/16777216:ℚ) (11840543345997,11840543346013) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw483,pw483,pw484,pw485]⟩

private def pw486 := cornerPower qLo qHi (1932429/33554432:ℚ) (108444374617,108444374623) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (164723/33554432:ℚ) (2189416984,2189416987) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (29524851/33554432:ℚ) (8164621061804,8164621061818) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (35816307/33554432:ℚ) (11089282152814,11089282152824) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw486,pw487,pw488,pw489]⟩

private def shift_101010100 : Fin 3 → ℚ := ![(16251855/16777216:ℚ), (-822255/2097152:ℚ), (52485/131072:ℚ)]

private def mixed_101010100 : ℚ := (-883643/131072:ℚ)

private def form_101010100 : CornerBilinear := cornerBilinearOf 0 shift_101010100 mixed_101010100

private theorem check_101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100) (cross:=mixed_101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100) (ps:=profiles) box_101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt51 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw101,pw48,pw93] (by decide +kernel) (gx:=gap27Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_101010101 : RayRectangle := box_10101010.half true true

private def box_1010101010 : RayRectangle := box_101010101.half false false

private def box_10101010100 : RayRectangle := box_1010101010.half true false

private def pw490 := cornerPower qLo qHi (425961/33554432:ℚ) (9869808533,9869808536) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (31031319/33554432:ℚ) (8834684986807,8834684986817) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (35225623/33554432:ℚ) (10800817861338,10800817861346) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw490,pw490,pw491,pw492]⟩

private def pw493 := cornerPower qLo qHi (1078831/33554432:ℚ) (43050040767,43050040772) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (30255/33554432:ℚ) (149232734,149232737) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (31427025/33554432:ℚ) (9013909078358,9013909078367) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (34572753/33554432:ℚ) (10485261519854,10485261519860) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw15,pw160,![pw493,pw494,pw495,pw496]⟩

private def shift_10101010100 : Fin 3 → ℚ := ![(16573823/16777216:ℚ), (-119933/262144:ℚ), (92731/131072:ℚ)]

private def mixed_10101010100 : ℚ := (-249753/16384:ℚ)

private def form_10101010100 : CornerBilinear := cornerBilinearOf 0 shift_10101010100 mixed_10101010100

private theorem check_10101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010100) (cross:=mixed_10101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010100) (ps:=profiles) box_10101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt57 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw161,pw48,pw29] (by decide +kernel) (gx:=gap28Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10101010101 : RayRectangle := box_1010101010.half true true

private def box_101010101010 : RayRectangle := box_10101010101.half false false

private def box_1010101010100 : RayRectangle := box_101010101010.half true false

private def pw497 := cornerPower qLo qHi (428637/33554432:ℚ) (9968264164,9968264167) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (32077219/33554432:ℚ) (9311270407427,9311270407435) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (34174371/33554432:ℚ) (10294410056983,10294410056988) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw160,pw160,![pw497,pw497,pw498,pw499]⟩

private def pw500 := cornerPower qLo qHi (714489/33554432:ℚ) (22404334766,22404334770) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (190201/33554432:ℚ) (2749938281,2749938284) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (32315655/33554432:ℚ) (9421207752189,9421207752196) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (33888519/33554432:ℚ) (10158266799796,10158266799800) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw160,pw207,![pw500,pw501,pw502,pw503]⟩

private def gap45Cap : ℚ := 4*(pw207.cert.values.hi)

private theorem gap45 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_uniform pw207 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101010100 : Fin 3 → ℚ := ![(16417375/16777216:ℚ), (-29053/131072:ℚ), (53619/131072:ℚ)]

private def mixed_1010101010100 : ℚ := (-65473/4096:ℚ)

private def form_1010101010100 : CornerBilinear := cornerBilinearOf 0 shift_1010101010100 mixed_1010101010100

private theorem check_1010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101010100) (cross:=mixed_1010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101010100) (ps:=profiles) box_1010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt61 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw161,pw22,pw21] (by decide +kernel) (gx:=gap45Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1010101010101 : RayRectangle := box_101010101010.half true true

private def box_10101010101010 : RayRectangle := box_1010101010101.half false false

private def pw504 := cornerPower qLo qHi (214955/16777216:ℚ) (10015226987,10015226991) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (16300117/16777216:ℚ) (9553042914564,9553042914570) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (16824405/16777216:ℚ) (10044616639827,10044616639831) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw207,pw207,![pw504,pw504,pw505,pw506]⟩

private def pw507 := cornerPower qLo qHi (715637/33554432:ℚ) (22461417056,22461417059) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (191349/33554432:ℚ) (2776291665,2776291668) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (32838795/33554432:ℚ) (9664079741988,9664079741993) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (33363083/33554432:ℚ) (9909766095202,9909766095206) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw207,pw104,![pw507,pw508,pw509,pw510]⟩

private def shift_10101010101010 : Fin 3 → ℚ := ![(4103587/4194304:ℚ), (-90625/262144:ℚ), (104211/262144:ℚ)]

private def mixed_10101010101010 : ℚ := (-63897/2048:ℚ)

private def form_10101010101010 : CornerBilinear := cornerBilinearOf 0 shift_10101010101010 mixed_10101010101010

private theorem check_10101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010101010) (cross:=mixed_10101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010101010) (ps:=profiles) box_10101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt68 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw21] (by decide +kernel) (gx:=gap29Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_10101010101011 : RayRectangle := box_1010101010101.half false true

private def pw511 := cornerPower qLo qHi (1080297/33554432:ℚ) (43142797545,43142797550) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (31721/33554432:ℚ) (160855020,160855023) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (32474135/33554432:ℚ) (9494542388207,9494542388213) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (33522711/33554432:ℚ) (9985020550431,9985020550434) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw160,pw104,![pw511,pw512,pw513,pw514]⟩

private def shift_10101010101011 : Fin 3 → ℚ := ![(16426239/16777216:ℚ), (-25629/65536:ℚ), (28249/131072:ℚ)]

private def mixed_10101010101011 : ℚ := (-80081/4096:ℚ)

private def form_10101010101011 : CornerBilinear := cornerBilinearOf 0 shift_10101010101011 mixed_10101010101011

private theorem check_10101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010101011) (cross:=mixed_10101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010101011) (ps:=profiles) box_10101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt121 pt119 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw208,pw22,pw21] (by decide +kernel) (gx:=gap30Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010101010101 :=
  adaptiveCornerCheck_split box_1010101010101 false check_10101010101010 check_10101010101011

private theorem check_101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101010101010 :=
  adaptiveCornerCheck_split box_101010101010 true check_1010101010100 check_1010101010101

private def box_101010101011 : RayRectangle := box_10101010101.half false true

private def pw515 := cornerPower qLo qHi (121127/2097152:ℚ) (108943156983,108943156989) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (9945/2097152:ℚ) (2072561047,2072561050) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (1976025/2097152:ℚ) (9100150449656,9100150449665) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (2107097/2097152:ℚ) (10075265408004,10075265408007) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw15,pw104,![pw515,pw516,pw517,pw518]⟩

private def shift_101010101011 : Fin 3 → ℚ := ![(8277327/8388608:ℚ), (-333447/524288:ℚ), (80169/524288:ℚ)]

private def mixed_101010101011 : ℚ := (-207541/16384:ℚ)

private def form_101010101011 : CornerBilinear := cornerBilinearOf 0 shift_101010101011 mixed_101010101011

private theorem check_101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101011) (cross:=mixed_101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101011) (ps:=profiles) box_101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt122 pt117 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw208,pw48,pw21] (by decide +kernel) (gx:=gap31Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_10101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101010101 :=
  adaptiveCornerCheck_split box_10101010101 false check_101010101010 check_101010101011

private theorem check_1010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010101010 :=
  adaptiveCornerCheck_split box_1010101010 true check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half false true

private def pw519 := cornerPower qLo qHi (824507/8388608:ℚ) (253021443229,253021443238) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (224069/8388608:ℚ) (32089697329,32089697334) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (7564101/8388608:ℚ) (8487573415692,8487573415704) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (8612677/8388608:ℚ) (10426656416959,10426656416965) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw17,pw104,![pw519,pw520,pw521,pw522]⟩

private def shift_1010101011 : Fin 3 → ℚ := ![(4049795/4194304:ℚ), (-77855/262144:ℚ), (-609967/1048576:ℚ)]

private def mixed_1010101011 : ℚ := (18309/8192:ℚ)

private def form_1010101011 : CornerBilinear := cornerBilinearOf 0 shift_1010101011 mixed_1010101011

private theorem check_1010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101011) (cross:=mixed_1010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101011) (ps:=profiles) box_1010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt123 pt115 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw208,pw48,pw20] (by decide +kernel) (gx:=gap38Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101010101 :=
  adaptiveCornerCheck_split box_101010101 false check_1010101010 check_1010101011

private theorem check_10101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_split box_10101010 true check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half false true

private def pw523 := cornerPower qLo qHi (2851735/16777216:ℚ) (602831382107,602831382121) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (1342569/16777216:ℚ) (182658391295,182658391303) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (13925481/16777216:ℚ) (7443225456345,7443225456362) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (18119785/16777216:ℚ) (11297706289311,11297706289323) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw65,pw104,![pw523,pw524,pw525,pw526]⟩

private def shift_10101011 : Fin 3 → ℚ := ![(7942315/8388608:ℚ), (-154145/1048576:ℚ), (-307827/524288:ℚ)]

private def mixed_10101011 : ℚ := (225261/131072:ℚ)

private def form_10101011 : CornerBilinear := cornerBilinearOf 0 shift_10101011 mixed_10101011

private theorem check_10101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101011) (cross:=mixed_10101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101011) (ps:=profiles) box_10101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt124 pt113 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw167,pw209,pw182,pw168] (by decide +kernel) (gx:=gap39Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_1010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 false check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 true check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half false true

private def pw527 := cornerPower qLo qHi (10151359/33554432:ℚ) (1503303707044,1503303707066) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (6625857/33554432:ℚ) (764507065221,764507065238) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (23403073/33554432:ℚ) (5649237274016,5649237274041) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (40180289/33554432:ℚ) (13305897725336,13305897725365) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw30,pw104,![pw527,pw528,pw529,pw530]⟩

private def shift_101011 : Fin 3 → ℚ := ![(15521635/16777216:ℚ), (-253585/4194304:ℚ), (-1872999/4194304:ℚ)]

private def mixed_101011 : ℚ := (770047/1048576:ℚ)

private def form_101011 : CornerBilinear := cornerBilinearOf 0 shift_101011 mixed_101011

private theorem check_101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011) (cross:=mixed_101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011) (ps:=profiles) box_101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt125 pt111 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw177,pw162,pw61,pw113] (by decide +kernel) (gx:=gap41Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_10101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 false check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def pw531 := cornerPower qLo qHi (18537975/33554432:ℚ) (3904584428297,3904584428325) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (15016457/33554432:ℚ) (2796140349874,2796140349901) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (48570889/33554432:ℚ) (17971587497611,17971587497685) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw0,pw104,![pw531,pw532,pw532,pw533]⟩

private def pw534 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw535 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_1011 : Fin 3 → ℚ := ![(15012473/16777216:ℚ), (249/1048576:ℚ), (-2443015/8388608:ℚ)]

private def mixed_1011 : ℚ := (262285/1048576:ℚ)

private def form_1011 : CornerBilinear := cornerBilinearOf 0 shift_1011 mixed_1011

private theorem check_1011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011) (cross:=mixed_1011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011) (ps:=profiles) box_1011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt126 pt109 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw534,pw102,pw92,pw535] (by decide +kernel) (gx:=gap43Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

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

private def box_11000000000000 : RayRectangle := box_1100000000000.half false false

private def box_110000000000000 : RayRectangle := box_11000000000000.half true false

private def box_1100000000000000 : RayRectangle := box_110000000000000.half false false

private def box_11000000000000000 : RayRectangle := box_1100000000000000.half true false

private def pw536 := cornerPower qLo qHi (564695/33554432:ℚ) (15430430462,15430430466) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (302551/33554432:ℚ) (5738902882,5738902885) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (32989737/33554432:ℚ) (9734579151094,9734579151099) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (33251881/33554432:ℚ) (9857465692002,9857465692006) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw257,pw104,![pw536,pw537,pw538,pw539]⟩

private def pw540 := cornerPower qLo qHi (614931/33554432:ℚ) (17662060947,17662060950) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (221715/33554432:ℚ) (3506334653,3506334657) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (33070573/33554432:ℚ) (9772412358961,9772412358966) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (33201645/33554432:ℚ) (9833872260283,9833872260287) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw257,pw290,![pw540,pw541,pw542,pw543]⟩

private def shift_11000000000000000 : Fin 3 → ℚ := ![(4103587/4194304:ℚ), (-70755/131072:ℚ), (58477/65536:ℚ)]

private def mixed_11000000000000000 : ℚ := (-43177/512:ℚ)

private def form_11000000000000000 : CornerBilinear := cornerBilinearOf 0 shift_11000000000000000 mixed_11000000000000000

private theorem check_11000000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000000) (cross:=mixed_11000000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000000) (ps:=profiles) box_11000000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt94 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap32Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_11000000000000001 : RayRectangle := box_1100000000000000.half true true

private def pw544 := cornerPower qLo qHi (644073/33554432:ℚ) (19006971541,19006971545) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (119785/33554432:ℚ) (1321435768,1321435772) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (33172503/33554432:ℚ) (9820195230682,9820195230686) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw257,pw257,![pw544,pw545,pw546,pw546]⟩

private def shift_11000000000000001 : Fin 3 → ℚ := ![(16422271/16777216:ℚ), (-24943/32768:ℚ), (25277/32768:ℚ)]

private def mixed_11000000000000001 : ℚ := (-885/32:ℚ)

private def form_11000000000000001 : CornerBilinear := cornerBilinearOf 0 shift_11000000000000001 mixed_11000000000000001

private theorem check_11000000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000001) (cross:=mixed_11000000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000001) (ps:=profiles) box_11000000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt95 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap32Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_1100000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000000 :=
  adaptiveCornerCheck_split box_1100000000000000 true check_11000000000000000 check_11000000000000001

private def box_1100000000000001 : RayRectangle := box_110000000000000.half false true

private def pw547 := cornerPower qLo qHi (860283/33554432:ℚ) (30071328338,30071328342) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (73851/33554432:ℚ) (613947074,613947077) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (32956293/33554432:ℚ) (9718942392751,9718942392756) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (33218437/33554432:ℚ) (9841756332827,9841756332831) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw207,pw257,![pw547,pw548,pw549,pw550]⟩

private def shift_1100000000000001 : Fin 3 → ℚ := ![(16363463/16777216:ℚ), (-9935/65536:ℚ), (58481/65536:ℚ)]

private def mixed_1100000000000001 : ℚ := (-16317/256:ℚ)

private def form_1100000000000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000000000001 mixed_1100000000000001

private theorem check_1100000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000001) (cross:=mixed_1100000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000001) (ps:=profiles) box_1100000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt130 pt121 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_110000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_split box_110000000000000 false check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half true true

private def pw551 := cornerPower qLo qHi (62459/2097152:ℚ) (38132206550,38132206555) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (3077/2097152:ℚ) (322853076,322853079) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (2067461/2097152:ℚ) (9776535645985,9776535645990) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw207,pw207,![pw551,pw552,pw553,pw553]⟩

private def shift_110000000000001 : Fin 3 → ℚ := ![(16658833/16777216:ℚ), (-340695/262144:ℚ), (-67727/65536:ℚ)]

private def mixed_110000000000001 : ℚ := (127465/2048:ℚ)

private def form_110000000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000000001 mixed_110000000000001

private theorem check_110000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000001) (cross:=mixed_110000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000001) (ps:=profiles) box_110000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt97 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw208,pw208,pw22,pw22] (by decide +kernel) (gx:=gap29Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_11000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 true check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half false true

private def pw554 := cornerPower qLo qHi (738703/16777216:ℚ) (70858924421,70858924426) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (47729/16777216:ℚ) (922113619,922113622) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (16300657/16777216:ℚ) (9553544526620,9553544526626) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (16562801/16777216:ℚ) (9798198238016,9798198238021) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw160,pw207,![pw554,pw555,pw556,pw557]⟩

private def shift_11000000000001 : Fin 3 → ℚ := ![(16426239/16777216:ℚ), (-25629/65536:ℚ), (91839/262144:ℚ)]

private def mixed_11000000000001 : ℚ := (-56701/2048:ℚ)

private def form_11000000000001 : CornerBilinear := cornerBilinearOf 0 shift_11000000000001 mixed_11000000000001

private theorem check_11000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000001) (cross:=mixed_11000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000001) (ps:=profiles) box_11000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt132 pt122 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw208,pw22,pw22] (by decide +kernel) (gx:=gap30Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_1100000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 false check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def box_11000000000010 : RayRectangle := box_1100000000001.half false false

private def pw558 := cornerPower qLo qHi (1373005/33554432:ℚ) (63088293766,63088293771) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (199859/33554432:ℚ) (2974520312,2974520315) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (33230003/33554432:ℚ) (9847188083367,9847188083371) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (32705715/33554432:ℚ) (9602080023496,9602080023502) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw207,pw160,![pw558,pw559,pw560,pw561]⟩

private def shift_11000000000010 : Fin 3 → ℚ := ![(16611879/16777216:ℚ), (-99101/131072:ℚ), (-111977/131072:ℚ)]

private def mixed_11000000000010 : ℚ := (112437/4096:ℚ)

private def form_11000000000010 : CornerBilinear := cornerBilinearOf 0 shift_11000000000010 mixed_11000000000010

private theorem check_11000000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000010) (cross:=mixed_11000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000010) (ps:=profiles) box_11000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt99 pt132 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw208,pw22,pw22] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_11000000000011 : RayRectangle := box_1100000000001.half false true

private def pw562 := cornerPower qLo qHi (856247/16777216:ℚ) (89544091225,89544091231) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (192329/16777216:ℚ) (8396585310,8396585314) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (16445257/16777216:ℚ) (9688214467637,9688214467642) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw160,pw160,![pw562,pw563,pw564,pw564]⟩

private def shift_11000000000011 : Fin 3 → ℚ := ![(2096021/2097152:ℚ), (-354491/262144:ℚ), (-125045/131072:ℚ)]

private def mixed_11000000000011 : ℚ := (138573/4096:ℚ)

private def form_11000000000011 : CornerBilinear := cornerBilinearOf 0 shift_11000000000011 mixed_11000000000011

private theorem check_11000000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011) (cross:=mixed_11000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011) (ps:=profiles) box_11000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt134 pt133 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw208,pw22,pw22] (by decide +kernel) (gx:=gap30Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_1100000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 false check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw565 := cornerPower qLo qHi (2525967/33554432:ℚ) (165796900176,165796900184) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (619761/33554432:ℚ) (17882443189,17882443193) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (32077041/33554432:ℚ) (9311188513722,9311188513730) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (33125617/33554432:ℚ) (9798205270241,9798205270245) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw15,pw160,![pw565,pw566,pw567,pw568]⟩

private def shift_110000000001 : Fin 3 → ℚ := ![(8277327/8388608:ℚ), (-333447/524288:ℚ), (-152171/524288:ℚ)]

private def mixed_110000000001 : ℚ := (22131/8192:ℚ)

private def form_110000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000001 mixed_110000000001

private theorem check_110000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001) (cross:=mixed_110000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001) (ps:=profiles) box_110000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt135 pt123 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw208,pw22,pw21] (by decide +kernel) (gx:=gap31Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def box_1100000000100 : RayRectangle := box_110000000010.half false false

private def pw569 := cornerPower qLo qHi (68999/1048576:ℚ) (133955109910,133955109917) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (12921/1048576:ℚ) (9415103431,9415103434) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (1045113/1048576:ℚ) (9947706022928,9947706022932) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (995961/1048576:ℚ) (9216458523550,9216458523558) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw207,pw15,![pw569,pw570,pw571,pw572]⟩

private def shift_1100000000100 : Fin 3 → ℚ := ![(8287957/8388608:ℚ), (-18649/65536:ℚ), (-411943/524288:ℚ)]

private def mixed_1100000000100 : ℚ := (25317/2048:ℚ)

private def form_1100000000100 : CornerBilinear := cornerBilinearOf 0 shift_1100000000100 mixed_1100000000100

private theorem check_1100000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100) (cross:=mixed_1100000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100) (ps:=profiles) box_1100000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt101 pt134 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw208,pw21,pw22] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_1100000000101 : RayRectangle := box_110000000010.half false true

private def pw573 := cornerPower qLo qHi (2356957/33554432:ℚ) (148561766063,148561766070) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (788771/33554432:ℚ) (26206844539,26206844543) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (33294627/33554432:ℚ) (9877557858142,9877557858145) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (32246051/33554432:ℚ) (9389065741019,9389065741026) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw160,pw15,![pw573,pw574,pw575,pw576]⟩

private def shift_1100000000101 : Fin 3 → ℚ := ![(16769163/16777216:ℚ), (-267845/262144:ℚ), (-501175/524288:ℚ)]

private def mixed_1100000000101 : ℚ := (47625/2048:ℚ)

private def form_1100000000101 : CornerBilinear := cornerBilinearOf 0 shift_1100000000101 mixed_1100000000101

private theorem check_1100000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101) (cross:=mixed_1100000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101) (ps:=profiles) box_1100000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt137 pt135 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw208,pw22,pw22] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_110000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 false check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw577 := cornerPower qLo qHi (2961813/33554432:ℚ) (213375624269,213375624278) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (1232491/33554432:ℚ) (53165816285,53165816290) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (32689771/33554432:ℚ) (9594661866538,9594661866544) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw577,pw578,pw579,pw579]⟩

private def shift_110000000011 : Fin 3 → ℚ := ![(16731275/16777216:ℚ), (-248901/262144:ℚ), (-41099/65536:ℚ)]

private def mixed_110000000011 : ℚ := (208617/16384:ℚ)

private def form_110000000011 : CornerBilinear := cornerBilinearOf 0 shift_110000000011 mixed_110000000011

private theorem check_110000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011) (cross:=mixed_110000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011) (ps:=profiles) box_110000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt138 pt136 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw209,pw161,pw22,pw22] (by decide +kernel) (gx:=gap31Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw580 := cornerPower qLo qHi (4348749/33554432:ℚ) (392217692242,392217692254) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (1942707/33554432:ℚ) (109359974362,109359974369) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (31302835/33554432:ℚ) (8957517662453,8957517662463) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (33399987/33554432:ℚ) (9927145308806,9927145308809) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw580,pw581,pw582,pw583]⟩

private def shift_1100000001 : Fin 3 → ℚ := ![(4049795/4194304:ℚ), (-77855/262144:ℚ), (51735/1048576:ℚ)]

private def mixed_1100000001 : ℚ := (-6735/16384:ℚ)

private def form_1100000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000001 mixed_1100000001

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001) (cross:=mixed_1100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001) (ps:=profiles) box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt139 pt124 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw222,pw161,pw22,pw21] (by decide +kernel) (gx:=gap38Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half false false

private def pw584 := cornerPower qLo qHi (3954017/33554432:ℚ) (337308527983,337308527994) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (764575/33554432:ℚ) (24944158417,24944158421) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (33794719/33554432:ℚ) (10113738409952,10113738409956) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (30124703/33554432:ℚ) (8429091619663,8429091619675) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw207,pw17,![pw584,pw585,pw586,pw587]⟩

private def shift_110000001000 : Fin 3 → ℚ := ![(16244825/16777216:ℚ), (41577/32768:ℚ), (-492797/1048576:ℚ)]

private def mixed_110000001000 : ℚ := (-51169/4096:ℚ)

private def form_110000001000 : CornerBilinear := cornerBilinearOf 0 shift_110000001000 mixed_110000001000

private theorem check_110000001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001000) (cross:=mixed_110000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001000) (ps:=profiles) box_110000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt103 pt137 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw208,pw21,pw48] (by decide +kernel) (gx:=gap29Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_110000001001 : RayRectangle := box_11000000100.half false true

private def pw588 := cornerPower qLo qHi (4156095/33554432:ℚ) (365037011133,365037011144) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (1086785/33554432:ℚ) (43554190201,43554190205) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (33592641/33554432:ℚ) (10018054246504,10018054246507) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (30446913/33554432:ℚ) (8572432646577,8572432646589) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw160,pw17,![pw588,pw589,pw590,pw591]⟩

private def shift_110000001001 : Fin 3 → ℚ := ![(16411197/16777216:ℚ), (41561/65536:ℚ), (-20137/32768:ℚ)]

private def mixed_110000001001 : ℚ := (-53089/16384:ℚ)

private def form_110000001001 : CornerBilinear := cornerBilinearOf 0 shift_110000001001 mixed_110000001001

private theorem check_110000001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001001) (cross:=mixed_110000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001001) (ps:=profiles) box_110000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt141 pt138 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw161,pw21,pw48] (by decide +kernel) (gx:=gap30Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_11000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_split box_11000000100 false check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw592 := cornerPower qLo qHi (2187627/16777216:ℚ) (396013310139,396013310150) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (958101/16777216:ℚ) (107004609941,107004609947) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (16686741/16777216:ℚ) (9914662162584,9914662162587) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (15638165/16777216:ℚ) (8945499357452,8945499357462) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw592,pw593,pw594,pw595]⟩

private def shift_11000000101 : Fin 3 → ℚ := ![(8604975/8388608:ℚ), (-466265/524288:ℚ), (-1136259/1048576:ℚ)]

private def mixed_11000000101 : ℚ := (385697/32768:ℚ)

private def form_11000000101 : CornerBilinear := cornerBilinearOf 0 shift_11000000101 mixed_11000000101

private theorem check_11000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000101) (cross:=mixed_11000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000101) (ps:=profiles) box_11000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt142 pt139 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw222,pw161,pw21,pw22] (by decide +kernel) (gx:=gap31Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw596 := cornerPower qLo qHi (1317615/8388608:ℚ) (531920189049,531920189062) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (779537/8388608:ℚ) (231500228624,231500228633) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (8119569/8388608:ℚ) (9496461396559,9496461396565) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw596,pw597,pw598,pw598]⟩

private def shift_1100000011 : Fin 3 → ℚ := ![(8553755/8388608:ℚ), (-415045/524288:ℚ), (-856595/1048576:ℚ)]

private def mixed_1100000011 : ℚ := (245865/32768:ℚ)

private def form_1100000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000011 mixed_1100000011

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011) (cross:=mixed_1100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011) (ps:=profiles) box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt143 pt140 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw167,pw209,pw22,pw22] (by decide +kernel) (gx:=gap38Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def pw599 := cornerPower qLo qHi (3431087/16777216:ℚ) (808172568641,808172568657) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (1811793/16777216:ℚ) (293736088495,293736088505) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (14394705/16777216:ℚ) (7844636931338,7844636931353) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (17540433/16777216:ℚ) (10730553691018,10730553691026) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw65,pw15,![pw599,pw600,pw601,pw602]⟩

private def shift_110000010 : Fin 3 → ℚ := ![(7942315/8388608:ℚ), (-154145/1048576:ℚ), (52919/524288:ℚ)]

private def mixed_110000010 : ℚ := (-107983/131072:ℚ)

private def form_110000010 : CornerBilinear := cornerBilinearOf 0 shift_110000010 mixed_110000010

private theorem check_110000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000010) (cross:=mixed_110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000010) (ps:=profiles) box_110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt140 pt125 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw101,pw19,pw20] (by decide +kernel) (gx:=gap39Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw603 := cornerPower qLo qHi (3915251/16777216:ℚ) (996246121184,996246121202) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (2376205/16777216:ℚ) (451467805313,451467805325) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (14959117/16777216:ℚ) (8337709852569,8337709852582) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (17056269/16777216:ℚ) (10264904059762,10264904059767) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw65,pw17,![pw603,pw604,pw605,pw606]⟩

private def shift_110000011 : Fin 3 → ℚ := ![(7908493/8388608:ℚ), (-46207/262144:ℚ), (86741/524288:ℚ)]

private def mixed_110000011 : ℚ := (-46617/131072:ℚ)

private def form_110000011 : CornerBilinear := cornerBilinearOf 0 shift_110000011 mixed_110000011

private theorem check_110000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000011) (cross:=mixed_110000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000011) (ps:=profiles) box_110000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt144 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw222,pw48,pw29] (by decide +kernel) (gx:=gap39Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half false false

private def pw607 := cornerPower qLo qHi (6869995/33554432:ℚ) (809632957063,809632957079) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (2567189/33554432:ℚ) (170105737991,170105737999) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (35073045/33554432:ℚ) (10726762245820,10726762245828) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (27733013/33554432:ℚ) (7393326020527,7393326020545) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw160,pw65,![pw607,pw608,pw609,pw610]⟩

private def shift_1100001000 : Fin 3 → ℚ := ![(15814243/16777216:ℚ), (22533/262144:ℚ), (-138753/524288:ℚ)]

private def mixed_1100001000 : ℚ := (-7717/8192:ℚ)

private def form_1100001000 : CornerBilinear := cornerBilinearOf 0 shift_1100001000 mixed_1100001000

private theorem check_1100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000) (cross:=mixed_1100001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000) (ps:=profiles) box_1100001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt104 pt142 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw209,pw20,pw19] (by decide +kernel) (gx:=gap45Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_1100001001 : RayRectangle := box_110000100.half false true

private def pw611 := cornerPower qLo qHi (1865613/8388608:ℚ) (923056238274,923056238292) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (755827/8388608:ℚ) (220439903327,220439903336) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (8620147/8388608:ℚ) (10440993362614,10440993362620) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (7047283/8388608:ℚ) (7586976851769,7586976851786) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw15,pw65,![pw611,pw612,pw613,pw614]⟩

private def shift_1100001001 : Fin 3 → ℚ := ![(7590441/8388608:ℚ), (678427/524288:ℚ), (-121725/1048576:ℚ)]

private def mixed_1100001001 : ℚ := (-186649/32768:ℚ)

private def form_1100001001 : CornerBilinear := cornerBilinearOf 0 shift_1100001001 mixed_1100001001

private theorem check_1100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001001) (cross:=mixed_1100001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001001) (ps:=profiles) box_1100001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt147 pt143 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw209,pw29,pw19] (by decide +kernel) (gx:=gap31Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_split box_110000100 false check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def box_1100001010 : RayRectangle := box_110000101.half true false

private def pw615 := cornerPower qLo qHi (769931/4194304:ℚ) (680985353333,680985353349) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (278645/4194304:ℚ) (135998603559,135998603566) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (4210805/4194304:ℚ) (10062426432871,10062426432875) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (3686517/4194304:ℚ) (8150286862377,8150286862392) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw15,pw183,![pw615,pw616,pw617,pw618]⟩

private def pw619 := cornerPower qLo qHi (1663421/8388608:ℚ) (769602223194,769602223210) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (958019/8388608:ℚ) (320970285214,320970285224) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (8298051/8388608:ℚ) (9829440606466,9829440606470) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (7773763/8388608:ℚ) (8863461284475,8863461284485) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw17,pw183,![pw619,pw620,pw621,pw622]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw101.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw101 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001010 : Fin 3 → ℚ := ![(2208437/2097152:ℚ), (-324285/524288:ℚ), (-284147/262144:ℚ)]

private def mixed_1100001010 : ℚ := (200485/32768:ℚ)

private def form_1100001010 : CornerBilinear := cornerBilinearOf 0 shift_1100001010 mixed_1100001010

private theorem check_1100001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001010) (cross:=mixed_1100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001010) (ps:=profiles) box_1100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt149 pt144 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw162,pw101,pw21,pw48] (by decide +kernel) (gx:=gap38Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1100001011 : RayRectangle := box_110000101.half true true

private def pw623 := cornerPower qLo qHi (8203127/33554432:ℚ) (1072424600398,1072424600417) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (4379785/33554432:ℚ) (396663516287,396663516299) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (33739913/33554432:ℚ) (10087754537111,10087754537115) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (29545609/33554432:ℚ) (8173721076749,8173721076763) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw17,pw65,![pw623,pw624,pw625,pw626]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw167.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw167 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001011 : Fin 3 → ℚ := ![(14281699/16777216:ℚ), (1293657/1048576:ℚ), (-7989/1048576:ℚ)]

private def mixed_1100001011 : ℚ := (-246439/65536:ℚ)

private def form_1100001011 : CornerBilinear := cornerBilinearOf 0 shift_1100001011 mixed_1100001011

private theorem check_1100001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001011) (cross:=mixed_1100001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001011) (ps:=profiles) box_1100001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt148 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw222,pw21,pw19] (by decide +kernel) (gx:=gap38Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_split box_110000101 true check_1100001010 check_1100001011

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def box_110000110 : RayRectangle := box_11000011.half true false

private def pw627 := cornerPower qLo qHi (8812965/33554432:ℚ) (1201507917062,1201507917082) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (5867099/33554432:ℚ) (630472192039,630472192054) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (31032923/33554432:ℚ) (8835408790432,8835408790443) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (33130075/33554432:ℚ) (9800295330016,9800295330020) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw65,pw183,![pw627,pw628,pw629,pw630]⟩

private def shift_110000110 : Fin 3 → ℚ := ![(1102173/1048576:ℚ), (-316103/524288:ℚ), (-735409/1048576:ℚ)]

private def mixed_110000110 : ℚ := (400761/131072:ℚ)

private def form_110000110 : CornerBilinear := cornerBilinearOf 0 shift_110000110 mixed_110000110

private theorem check_110000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000110) (cross:=mixed_110000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000110) (ps:=profiles) box_110000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt150 pt146 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw167,pw22,pw21] (by decide +kernel) (gx:=gap39Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_110000111 : RayRectangle := box_11000011.half true true

private def box_1100001110 : RayRectangle := box_110000111.half false false

private def pw631 := cornerPower qLo qHi (7485453/33554432:ℚ) (927569634815,927569634833) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (5097459/33554432:ℚ) (504513499211,504513499224) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (32360435/33554432:ℚ) (9441907861827,9441907861834) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw183,pw183,![pw631,pw632,pw633,pw633]⟩

private def pw634 := cornerPower qLo qHi (8851519/33554432:ℚ) (1209849491349,1209849491369) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (5828545/33554432:ℚ) (623918369269,623918369284) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (33091521/33554432:ℚ) (9782225365027,9782225365031) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (30994369/33554432:ℚ) (8818017390798,8818017390808) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw183,pw65,![pw634,pw635,pw636,pw637]⟩

private def shift_1100001110 : Fin 3 → ℚ := ![(17535661/16777216:ℚ), (-83331/262144:ℚ), (-867621/1048576:ℚ)]

private def mixed_1100001110 : ℚ := (183377/65536:ℚ)

private def form_1100001110 : CornerBilinear := cornerBilinearOf 0 shift_1100001110 mixed_1100001110

private theorem check_1100001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001110) (cross:=mixed_1100001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001110) (ps:=profiles) box_1100001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt151 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw167,pw21,pw48] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_1100001111 : RayRectangle := box_110000111.half false true

private def pw638 := cornerPower qLo qHi (9655473/33554432:ℚ) (1388586026960,1388586026981) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (7121743/33554432:ℚ) (857158125271,857158125288) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (32287567/33554432:ℚ) (9408232285321,9408232285328) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw638,pw639,pw640,pw640]⟩

private def shift_1100001111 : Fin 3 → ℚ := ![(22084519/16777216:ℚ), (-924805/524288:ℚ), (-472041/262144:ℚ)]

private def mixed_1100001111 : ℚ := (261779/32768:ℚ)

private def form_1100001111 : CornerBilinear := cornerBilinearOf 0 shift_1100001111 mixed_1100001111

private theorem check_1100001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001111) (cross:=mixed_1100001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001111) (ps:=profiles) box_1100001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt154 pt152 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw177,pw162,pw22,pw22] (by decide +kernel) (gx:=gap47Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_110000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000111 :=
  adaptiveCornerCheck_split box_110000111 false check_1100001110 check_1100001111

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_split box_11000011 true check_110000110 check_110000111

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw641 := cornerPower qLo qHi (12352413/33554432:ℚ) (2051772975984,2051772976009) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (8619107/33554432:ℚ) (1159888542925,1159888542945) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (25396323/33554432:ℚ) (6430618460893,6430618460915) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (37979235/33554432:ℚ) (12169287503590,12169287503609) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw30,pw17,![pw641,pw642,pw643,pw644]⟩

private def shift_1100010 : Fin 3 → ℚ := ![(15521635/16777216:ℚ), (-253585/4194304:ℚ), (22071/1048576:ℚ)]

private def mixed_1100010 : ℚ := (-37011/262144:ℚ)

private def form_1100010 : CornerBilinear := cornerBilinearOf 0 shift_1100010 mixed_1100010

private theorem check_1100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100010) (cross:=mixed_1100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100010) (ps:=profiles) box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt146 pt126 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw147,pw182,pw75] (by decide +kernel) (gx:=gap41Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw645 := cornerPower qLo qHi (908063/2097152:ℚ) (2653652523327,2653652523353) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (664801/2097152:ℚ) (1618831295545,1618831295568) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (1713377/2097152:ℚ) (7258999797258,7258999797277) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (2237665/2097152:ℚ) (11082576109715,11082576109726) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw30,pw65,![pw645,pw646,pw647,pw648]⟩

private def shift_1100011 : Fin 3 → ℚ := ![(3735493/4194304:ℚ), (24017/4194304:ℚ), (623805/2097152:ℚ)]

private def mixed_1100011 : ℚ := (-43953/65536:ℚ)

private def form_1100011 : CornerBilinear := cornerBilinearOf 0 shift_1100011 mixed_1100011

private theorem check_1100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100011) (cross:=mixed_1100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100011) (ps:=profiles) box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt155 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw317,pw48,pw168] (by decide +kernel) (gx:=gap41Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def pw649 := cornerPower qLo qHi (12294907/33554432:ℚ) (2036654169111,2036654169136) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (6579461/33554432:ℚ) (756039710581,756039710597) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (38036741/33554432:ℚ) (12198505022824,12198505022844) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (23356677/33554432:ℚ) (5631496829488,5631496829513) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw649,pw650,pw651,pw652]⟩

private def shift_11001000 : Fin 3 → ℚ := ![(15418931/16777216:ℚ), (-6973/32768:ℚ), (-89339/524288:ℚ)]

private def mixed_11001000 : ℚ := (76561/262144:ℚ)

private def form_11001000 : CornerBilinear := cornerBilinearOf 0 shift_11001000 mixed_11001000

private theorem check_11001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000) (cross:=mixed_11001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000) (ps:=profiles) box_11001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt105 pt148 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw162,pw49,pw61] (by decide +kernel) (gx:=gap28Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw653 := cornerPower qLo qHi (6699215/16777216:ℚ) (2333897735121,2333897735146) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (3786545/16777216:ℚ) (944840621036,944840621054) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (18466609/16777216:ℚ) (11642360456439,11642360456454) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (12175153/16777216:ℚ) (6015907558093,6015907558117) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw17,pw30,![pw653,pw654,pw655,pw656]⟩

private def shift_11001001 : Fin 3 → ℚ := ![(7262523/8388608:ℚ), (670749/1048576:ℚ), (-275303/4194304:ℚ)]

private def mixed_11001001 : ℚ := (-11339/8192:ℚ)

private def form_11001001 : CornerBilinear := cornerBilinearOf 0 shift_11001001 mixed_11001001

private theorem check_11001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001001) (cross:=mixed_11001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001001) (ps:=profiles) box_11001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt158 pt151 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw73,pw168,pw182] (by decide +kernel) (gx:=gap38Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def box_110010100 : RayRectangle := box_11001010.half false false

private def pw657 := cornerPower qLo qHi (5514433/16777216:ℚ) (1714414990544,1714414990568) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (2874175/16777216:ℚ) (610367120795,610367120810) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (17554239/16777216:ℚ) (10743943322963,10743943322971) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (13359935/16777216:ℚ) (6969836032445,6969836032465) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw17,pw76,![pw657,pw658,pw659,pw660]⟩

private def pw661 := cornerPower qLo qHi (12136895/33554432:ℚ) (1995324433786,1995324433810) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (6737473/33554432:ℚ) (785019370528,785019370544) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (34000449/33554432:ℚ) (10211496211908,10211496211913) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (27708993/33554432:ℚ) (7383179322092,7383179322110) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw183,pw76,![pw661,pw662,pw663,pw664]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw73.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110010100 : Fin 3 → ℚ := ![(13683803/16777216:ℚ), (659729/524288:ℚ), (190687/2097152:ℚ)]

private def mixed_110010100 : ℚ := (-459637/131072:ℚ)

private def form_110010100 : CornerBilinear := cornerBilinearOf 0 shift_110010100 mixed_110010100

private theorem check_110010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010100) (cross:=mixed_110010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010100) (ps:=profiles) box_110010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt160 pt154 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw162,pw29,pw19] (by decide +kernel) (gx:=gap46Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_110010101 : RayRectangle := box_11001010.half false true

private def pw665 := cornerPower qLo qHi (6159427/16777216:ℚ) (2042945020359,2042945020384) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (4326333/16777216:ℚ) (1167054529883,1167054529903) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (16909245/16777216:ℚ) (10125016060926,10125016060930) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (14812093/16777216:ℚ) (8208201998500,8208201998514) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw65,pw76,![pw665,pw666,pw667,pw668]⟩

private def shift_110010101 : Fin 3 → ℚ := ![(20640281/16777216:ℚ), (-124921/131072:ℚ), (-3054209/2097152:ℚ)]

private def mixed_110010101 : ℚ := (621995/131072:ℚ)

private def form_110010101 : CornerBilinear := cornerBilinearOf 0 shift_110010101 mixed_110010101

private theorem check_110010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010101) (cross:=mixed_110010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010101) (ps:=profiles) box_110010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt161 pt155 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw147,pw21,pw48] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_11001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_split box_11001010 false check_110010100 check_110010101

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw669 := cornerPower qLo qHi (1945999/4194304:ℚ) (2960653611511,2960653611538) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (1199729/4194304:ℚ) (1375470367105,1375470367126) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (4345457/4194304:ℚ) (10577174604441,10577174604448) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (3296881/4194304:ℚ) (6827813620424,6827813620444) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw65,pw30,![pw669,pw670,pw671,pw672]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw85.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11001011 : Fin 3 → ℚ := ![(2877077/4194304:ℚ), (1722943/1048576:ℚ), (303581/1048576:ℚ)]

private def mixed_11001011 : ℚ := (-439787/131072:ℚ)

private def form_11001011 : CornerBilinear := cornerBilinearOf 0 shift_11001011 mixed_11001011

private theorem check_11001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001011) (cross:=mixed_11001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001011) (ps:=profiles) box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt159 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw177,pw93,pw182] (by decide +kernel) (gx:=gap39Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def box_11001100 : RayRectangle := box_1100110.half false false

private def box_110011000 : RayRectangle := box_11001100.half true false

private def pw673 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (11005113/33554432:ℚ) (1708566432333,1708566432356) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (7869255/33554432:ℚ) (1004071927754,1004071927772) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (33035079/33554432:ℚ) (9755793636768,9755793636773) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (30937927/33554432:ℚ) (8792579675415,8792579675426) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw65,pw673,![pw674,pw675,pw676,pw677]⟩

private def pw678 := cornerPower qLo qHi (1501429/4194304:ℚ) (1962731486948,1962731486972) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (1120011/4194304:ℚ) (1233453782835,1233453782855) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (3741451/4194304:ℚ) (8343617953528,8343617953541) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (4265739/4194304:ℚ) (10271283329514,10271283329519) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw76,pw65,![pw678,pw679,pw680,pw681]⟩

private def pw682 := cornerPower qLo qHi (13083537/33554432:ℚ) (2247559250598,2247559250623) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (9985135/33554432:ℚ) (1464475659016,1464475659038) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (30956655/33554432:ℚ) (8801017147972,8801017147982) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (33053807/33554432:ℚ) (9764561013066,9764561013070) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw76,pw673,![pw682,pw683,pw684,pw685]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw73.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011000 : Fin 3 → ℚ := ![(19452501/16777216:ℚ), (-1368947/2097152:ℚ), (-428067/524288:ℚ)]

private def mixed_110011000 : ℚ := (277535/131072:ℚ)

private def form_110011000 : CornerBilinear := cornerBilinearOf 0 shift_110011000 mixed_110011000

private theorem check_110011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011000) (cross:=mixed_110011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011000) (ps:=profiles) box_110011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt164 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw177,pw22,pw21] (by decide +kernel) (gx:=gap48Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_110011001 : RayRectangle := box_11001100.half true true

private def pw686 := cornerPower qLo qHi (6960803/16777216:ℚ) (2479980981457,2479980981483) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (5622109/16777216:ℚ) (1767775455149,1767775455173) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (16107869/16777216:ℚ) (9375080359635,9375080359643) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw76,pw76,![pw686,pw687,pw688,pw688]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw177.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw177 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011001 : Fin 3 → ℚ := ![(2656797/2097152:ℚ), (-147477/131072:ℚ), (-1216509/1048576:ℚ)]

private def mixed_110011001 : ℚ := (59459/16384:ℚ)

private def form_110011001 : CornerBilinear := cornerBilinearOf 0 shift_110011001 mixed_110011001

private theorem check_110011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011001) (cross:=mixed_110011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011001) (ps:=profiles) box_110011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt162 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw317,pw21,pw22] (by decide +kernel) (gx:=gap48Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private theorem check_11001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001100 :=
  adaptiveCornerCheck_split box_11001100 true check_110011000 check_110011001

private def box_11001101 : RayRectangle := box_1100110.half false true

private def pw689 := cornerPower qLo qHi (16212963/33554432:ℚ) (3157404023351,3157404023379) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (13147165/33554432:ℚ) (2264908078260,2264908078285) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (29924381/33554432:ℚ) (8340425160727,8340425160741) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (34118685/33554432:ℚ) (10267835938168,10267835938173) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw30,pw76,![pw689,pw690,pw691,pw692]⟩

private def shift_11001101 : Fin 3 → ℚ := ![(8748087/8388608:ℚ), (-436431/1048576:ℚ), (-491679/2097152:ℚ)]

private def mixed_11001101 : ℚ := (226219/262144:ℚ)

private def form_11001101 : CornerBilinear := cornerBilinearOf 0 shift_11001101 mixed_11001101

private theorem check_11001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001101) (cross:=mixed_11001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001101) (ps:=profiles) box_11001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt167 pt157 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw112,pw48,pw20] (by decide +kernel) (gx:=gap49Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_split box_1100110 false check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def box_110011100 : RayRectangle := box_11001110.half false false

private def pw693 := cornerPower qLo qHi (13129987/33554432:ℚ) (2260219469139,2260219469164) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (9938685/33554432:ℚ) (1453692618361,1453692618383) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (33007357/33554432:ℚ) (9742821121606,9742821121610) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (30910205/33554432:ℚ) (8780095645390,8780095645401) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw673,pw76,![pw693,pw694,pw695,pw696]⟩

private def pw697 := cornerPower qLo qHi (509123/1048576:ℚ) (3181814893722,3181814893749) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (342845/1048576:ℚ) (1700189729584,1700189729608) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (1063741/1048576:ℚ) (10230192433000,10230192433005) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (867133/1048576:ℚ) (7399767743569,7399767743587) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw673,pw30,![pw697,pw698,pw699,pw700]⟩

private def shift_110011100 : Fin 3 → ℚ := ![(289009/262144:ℚ), (-6031/262144:ℚ), (-750371/1048576:ℚ)]

private def mixed_110011100 : ℚ := (87189/131072:ℚ)

private def form_110011100 : CornerBilinear := cornerBilinearOf 0 shift_110011100 mixed_110011100

private theorem check_110011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011100) (cross:=mixed_110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011100) (ps:=profiles) box_110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt163 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw317,pw29,pw19] (by decide +kernel) (gx:=gap50Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_110011101 : RayRectangle := box_11001110.half false true

private def pw701 := cornerPower qLo qHi (16453831/33554432:ℚ) (3232073834449,3232073834476) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (12906297/33554432:ℚ) (2199493105895,2199493105920) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (33877817/33554432:ℚ) (10153182737703,10153182737707) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (29683513/33554432:ℚ) (8234271169895,8234271169909) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw76,pw30,![pw701,pw702,pw703,pw704]⟩

private def shift_110011101 : Fin 3 → ℚ := ![(26537031/16777216:ℚ), (-1632215/1048576:ℚ), (-4213417/2097152:ℚ)]

private def mixed_110011101 : ℚ := (157431/32768:ℚ)

private def form_110011101 : CornerBilinear := cornerBilinearOf 0 shift_110011101 mixed_110011101

private theorem check_110011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011101) (cross:=mixed_110011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011101) (ps:=profiles) box_110011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt169 pt170 pt167 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw112,pw21,pw48] (by decide +kernel) (gx:=gap51Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_11001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_split box_11001110 false check_110011100 check_110011101

private def box_11001111 : RayRectangle := box_1100111.half false true

private def box_110011110 : RayRectangle := box_11001111.half true false

private def pw705 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (15234427/33554432:ℚ) (2860741972296,2860741972323) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (12028549/33554432:ℚ) (1967166487587,1967166487612) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (33000069/33554432:ℚ) (9739411758276,9739411758281) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (30902917/33554432:ℚ) (8776814732004,8776814732014) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw76,pw705,![pw706,pw707,pw708,pw709]⟩

private def pw710 := cornerPower qLo qHi (4317713/8388608:ℚ) (3490113508032,3490113508060) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (3546607/8388608:ℚ) (2555166701799,2555166701825) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (7740911/8388608:ℚ) (8804166647501,8804166647512) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (8265199/8388608:ℚ) (9767833607030,9767833607034) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw30,pw705,![pw710,pw711,pw712,pw713]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw85.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw85 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011110 : Fin 3 → ℚ := ![(22195383/16777216:ℚ), (-1723797/2097152:ℚ), (-1029041/1048576:ℚ)]

private def mixed_110011110 : ℚ := (63733/32768:ℚ)

private def form_110011110 : CornerBilinear := cornerBilinearOf 0 shift_110011110 mixed_110011110

private theorem check_110011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011110) (cross:=mixed_110011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011110) (ps:=profiles) box_110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt172 pt168 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw91,pw22,pw21] (by decide +kernel) (gx:=gap49Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_110011111 : RayRectangle := box_11001111.half true true

private def pw714 := cornerPower qLo qHi (9065055/16777216:ℚ) (3769303807367,3769303807394) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (7712161/16777216:ℚ) (2917465446303,2917465446330) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (16100769/16777216:ℚ) (9368531612006,9368531612013) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw714,pw715,pw716,pw716]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw91.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011111 : Fin 3 → ℚ := ![(11875479/8388608:ℚ), (-2460295/2097152:ℚ), (-625633/524288:ℚ)]

private def mixed_110011111 : ℚ := (180073/65536:ℚ)

private def form_110011111 : CornerBilinear := cornerBilinearOf 0 shift_110011111 mixed_110011111

private theorem check_110011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011111) (cross:=mixed_110011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011111) (ps:=profiles) box_110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt172 pt171 pt173 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw534,pw102,pw21,pw22] (by decide +kernel) (gx:=gap49Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_11001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_split box_11001111 true check_110011110 check_110011111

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

private def pw717 := cornerPower qLo qHi (22825433/33554432:ℚ) (5429837731100,5429837731126) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (19117607/33554432:ℚ) (4099847737064,4099847737092) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (44283431/33554432:ℚ) (15522951605323,15522951605372) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw0,pw65,![pw717,pw718,pw718,pw719]⟩

private def pw720 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(15012473/16777216:ℚ), (249/1048576:ℚ), (-2137/32768:ℚ)]

private def mixed_11010 : ℚ := (90191/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt157 pt127 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw74,pw61,pw720] (by decide +kernel) (gx:=gap43Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw721 := cornerPower qLo qHi (18715695/33554432:ℚ) (3964079673355,3964079673382) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (14838737/33554432:ℚ) (2743872049458,2743872049485) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (23227345/33554432:ℚ) (5582152948582,5582152948607) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (40004561/33554432:ℚ) (13213781770873,13213781770901) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw3,pw65,![pw721,pw722,pw723,pw724]⟩

private def pw725 := cornerPower qLo qHi (11359505/16777216:ℚ) (5389766813640,5389766813665) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (9612015/16777216:ℚ) (4136079934573,4136079934601) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (13806319/16777216:ℚ) (7342528084240,7342528084258) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (18000623/16777216:ℚ) (11180174025825,11180174025836) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw725,pw726,pw727,pw728]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw38.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110110 : Fin 3 → ℚ := ![(6709129/8388608:ℚ), (204915/2097152:ℚ), (349407/1048576:ℚ)]

private def mixed_110110 : ℚ := (-402213/1048576:ℚ)

private def form_110110 : CornerBilinear := cornerBilinearOf 0 shift_110110 mixed_110110

private theorem check_110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110110) (cross:=mixed_110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110110) (ps:=profiles) box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt157 pt174 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw74,pw48,pw75] (by decide +kernel) (gx:=gap54Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_110111 : RayRectangle := box_11011.half false true

private def pw729 := cornerPower qLo qHi (27076609/33554432:ℚ) (7117899285850,7117899285869) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (23255039/33554432:ℚ) (5592705518514,5592705518539) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (40032255/33554432:ℚ) (13228283180404,13228283180432) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw0,pw30,![pw729,pw730,pw730,pw731]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111 : Fin 3 → ℚ := ![(13650467/16777216:ℚ), (332427/4194304:ℚ), (233643/1048576:ℚ)]

private def mixed_110111 : ℚ := (-247861/1048576:ℚ)

private def form_110111 : CornerBilinear := cornerBilinearOf 0 shift_110111 mixed_110111

private theorem check_110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111) (cross:=mixed_110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111) (ps:=profiles) box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt176 pt177 pt175 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw92,pw61,pw113] (by decide +kernel) (gx:=gap55Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw732 := cornerPower qLo qHi (22688187/33554432:ℚ) (5378181652689,5378181652714) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (15060549/33554432:ℚ) (2809164306448,2809164306475) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (44420677/33554432:ℚ) (15599272782442,15599272782492) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw732,pw733,pw734,pw733]⟩

private def shift_111000 : Fin 3 → ℚ := ![(14981945/16777216:ℚ), (-108125/1048576:ℚ), (-496219/4194304:ℚ)]

private def mixed_111000 : ℚ := (91289/1048576:ℚ)

private def form_111000 : CornerBilinear := cornerBilinearOf 0 shift_111000 mixed_111000

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111000) (cross:=mixed_111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111000) (ps:=profiles) box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt107 pt159 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw102,pw128,pw18] (by decide +kernel) (gx:=gap27Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw735 := cornerPower qLo qHi (24792809/33554432:ℚ) (6190099637407,6190099637429) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (17150231/33554432:ℚ) (3451558677529,3451558677557) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (42316055/33554432:ℚ) (14444194992939,14444194992977) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw65,pw0,![pw735,pw736,pw737,pw736]⟩

private def shift_111001 : Fin 3 → ℚ := ![(14903045/16777216:ℚ), (-68675/1048576:ℚ), (-966089/8388608:ℚ)]

private def mixed_111001 : ℚ := (16235/262144:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 0 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt179 pt163 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw86,pw113,pw47] (by decide +kernel) (gx:=gap39Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw738 := cornerPower qLo qHi (5050105/8388608:ℚ) (4473947866088,4473947866115) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (3338503/8388608:ℚ) (2321646372280,2321646372306) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (9629959/8388608:ℚ) (12444974038274,12444974038295) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (5435655/8388608:ℚ) (5027276951270,5027276951296) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw65,pw3,![pw738,pw739,pw740,pw741]⟩

private def pw742 := cornerPower qLo qHi (2787473/4194304:ℚ) (5232986525152,5232986525178) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (1931119/4194304:ℚ) (2924852747104,2924852747131) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (4552559/4194304:ℚ) (11387222725335,11387222725348) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (2979695/4194304:ℚ) (5816368874746,5816368874770) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw76,pw3,![pw742,pw743,pw744,pw745]⟩

private def shift_1110100 : Fin 3 → ℚ := ![(3695829/8388608:ℚ), (3638363/2097152:ℚ), (994463/2097152:ℚ)]

private def mixed_1110100 : ℚ := (-1213525/524288:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 0 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt181 pt171 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw102,pw168,pw182] (by decide +kernel) (gx:=gap48Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def box_111010100 : RayRectangle := box_11101010.half false false

private def pw746 := cornerPower qLo qHi (625071/1048576:ℚ) (4404590956995,4404590957022) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (423505/1048576:ℚ) (2376482889017,2376482889043) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (1078865/1048576:ℚ) (10461682457396,10461682457402) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (816721/1048576:ℚ) (6729612494934,6729612494955) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw76,pw50,![pw746,pw747,pw748,pw749]⟩

private def pw750 := cornerPower qLo qHi (4330863/8388608:ℚ) (3506975817299,3506975817326) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (3533457/8388608:ℚ) (2540167109767,2540167109793) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (8252049/8388608:ℚ) (9743213638324,9743213638329) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (7727761/8388608:ℚ) (8780473375637,8780473375647) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw705,pw30,![pw750,pw751,pw752,pw753]⟩

private def pw754 := cornerPower qLo qHi (10207831/16777216:ℚ) (4549740310688,4549740310715) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (7617961/16777216:ℚ) (2861186936642,2861186936669) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (17055145/16777216:ℚ) (10263831928920,10263831928925) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (13909417/16777216:ℚ) (7429621128850,7429621128868) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw705,pw50,![pw754,pw755,pw756,pw757]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw38.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010100 : Fin 3 → ℚ := ![(30684419/16777216:ℚ), (-1645969/1048576:ℚ), (-4188675/2097152:ℚ)]

private def mixed_111010100 : ℚ := (456231/131072:ℚ)

private def form_111010100 : CornerBilinear := cornerBilinearOf 0 shift_111010100 mixed_111010100

private theorem check_111010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100) (cross:=mixed_111010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100) (ps:=profiles) box_111010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt183 pt184 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw102,pw21,pw19] (by decide +kernel) (gx:=gap52Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_111010101 : RayRectangle := box_11101010.half false true

private def pw758 := cornerPower qLo qHi (5149865/8388608:ℚ) (4614831702434,4614831702461) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (4287319/8388608:ℚ) (3451254056012,3451254056040) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (8481623/8388608:ℚ) (10176313724799,10176313724803) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (7433047/8388608:ℚ) (8255682468786,8255682468799) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw30,pw50,![pw758,pw759,pw760,pw761]⟩

private def shift_111010101 : Fin 3 → ℚ := ![(17454645/8388608:ℚ), (-1124761/524288:ℚ), (-2677539/1048576:ℚ)]

private def mixed_111010101 : ℚ := (155715/32768:ℚ)

private def form_111010101 : CornerBilinear := cornerBilinearOf 0 shift_111010101 mixed_111010101

private theorem check_111010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010101) (cross:=mixed_111010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010101) (ps:=profiles) box_111010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt184 pt185 pt174 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw86,pw21,pw48] (by decide +kernel) (gx:=gap53Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private theorem check_11101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_split box_11101010 false check_111010100 check_111010101

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw762 := cornerPower qLo qHi (12181057/16777216:ℚ) (6020531939589,6020531939613) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (8790463/16777216:ℚ) (3589947649267,3589947649294) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (17179071/16777216:ℚ) (10382287805327,10382287805333) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (12984767/16777216:ℚ) (6662178786839,6662178786861) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw762,pw763,pw764,pw765]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw59.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101011 : Fin 3 → ℚ := ![(-5961531/8388608:ℚ), (4412837/1048576:ℚ), (2097533/1048576:ℚ)]

private def mixed_11101011 : ℚ := (-732571/131072:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 0 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt183 pt182 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw86,pw20,pw182] (by decide +kernel) (gx:=gap49Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw766 := cornerPower qLo qHi (14467043/16777216:ℚ) (7907210797380,7907210797395) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (10698781/16777216:ℚ) (4901411368035,4901411368061) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (19087389/16777216:ℚ) (12268744021267,12268744021287) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw766,pw767,pw768,pw767]⟩

private def shift_111011 : Fin 3 → ℚ := ![(3644227/4194304:ℚ), (-28641/4194304:ℚ), (-209251/2097152:ℚ)]

private def mixed_111011 : ℚ := (20417/1048576:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 0 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt181 pt180 pt187 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw319,pw103,pw39] (by decide +kernel) (gx:=gap41Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def box_11110000 : RayRectangle := box_1111000.half false false

private def box_111100000 : RayRectangle := box_11110000.half true false

private def pw769 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (9700181/16777216:ℚ) (4196371519222,4196371519249) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (8125611/16777216:ℚ) (3169221368425,3169221368453) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (16514219/16777216:ℚ) (9752685399306,9752685399311) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (15465643/16777216:ℚ) (8789588441984,8789588441995) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw30,pw769,![pw770,pw771,pw772,pw773]⟩

private def pw774 := cornerPower qLo qHi (5090073/8388608:ℚ) (4530198181168,4530198181195) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (4347111/8388608:ℚ) (3527852104773,3527852104801) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (7492839/8388608:ℚ) (8361186152909,8361186152922) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (8541415/8388608:ℚ) (10290251376458,10290251376463) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw50,pw30,![pw774,pw775,pw776,pw777]⟩

private def pw778 := cornerPower qLo qHi (21409733/33554432:ℚ) (4905830880403,4905830880429) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (18436155/33554432:ℚ) (3870648022677,3870648022705) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (31019067/33554432:ℚ) (8829157004367,8829157004378) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (33116219/33554432:ℚ) (9793799711977,9793799711981) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw50,pw769,![pw778,pw779,pw780,pw781]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw38.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100000 : Fin 3 → ℚ := ![(12397901/8388608:ℚ), (-949759/1048576:ℚ), (-138115/131072:ℚ)]

private def mixed_111100000 : ℚ := (220811/131072:ℚ)

private def form_111100000 : CornerBilinear := cornerBilinearOf 0 shift_111100000 mixed_111100000

private theorem check_111100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100000) (cross:=mixed_111100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100000) (ps:=profiles) box_111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt174 pt189 pt190 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw319,pw534,pw22,pw21] (by decide +kernel) (gx:=gap56Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_111100001 : RayRectangle := box_11110000.half true true

private def pw782 := cornerPower qLo qHi (22303371/33554432:ℚ) (5234320721537,5234320721563) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (19639669/33554432:ℚ) (4278709435176,4278709435204) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (32222581/33554432:ℚ) (9378236813351,9378236813358) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw50,pw50,![pw782,pw783,pw784,pw784]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw534.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw534 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100001 : Fin 3 → ℚ := ![(6800695/4194304:ℚ), (-2661359/2097152:ℚ), (-686181/524288:ℚ)]

private def mixed_111100001 : ℚ := (76365/32768:ℚ)

private def form_111100001 : CornerBilinear := cornerBilinearOf 0 shift_111100001 mixed_111100001

private theorem check_111100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100001) (cross:=mixed_111100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100001) (ps:=profiles) box_111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt189 pt186 pt191 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw74,pw21,pw22] (by decide +kernel) (gx:=gap56Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private theorem check_11110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110000 :=
  adaptiveCornerCheck_split box_11110000 true check_111100000 check_111100001

private def box_11110001 : RayRectangle := box_1111000.half false true

private def pw785 := cornerPower qLo qHi (24472477/33554432:ℚ) (6063816904514,6063816904537) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (21664867/33554432:ℚ) (4998812528820,4998812528846) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (30053475/33554432:ℚ) (8397525063660,8397525063673) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (34247779/33554432:ℚ) (10329480075984,10329480075989) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw3,pw50,![pw785,pw786,pw787,pw788]⟩

private def shift_11110001 : Fin 3 → ℚ := ![(9887535/8388608:ℚ), (-510007/1048576:ℚ), (-793987/2097152:ℚ)]

private def mixed_11110001 : ℚ := (47403/65536:ℚ)

private def form_11110001 : CornerBilinear := cornerBilinearOf 0 shift_11110001 mixed_11110001

private theorem check_11110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110001) (cross:=mixed_11110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110001) (ps:=profiles) box_11110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt190 pt192 pt177 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw319,pw48,pw20] (by decide +kernel) (gx:=gap57Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def box_111100100 : RayRectangle := box_11110010.half false false

private def pw789 := cornerPower qLo qHi (5366865/8388608:ℚ) (4926812621822,4926812621848) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (4594607/8388608:ℚ) (3851456332569,3851456332596) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (8264623/8388608:ℚ) (9766754716053,9766754716057) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (7740335/8388608:ℚ) (8803128334713,8803128334723) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw769,pw50,![pw789,pw790,pw791,pw792]⟩

private def pw793 := cornerPower qLo qHi (24550699/33554432:ℚ) (6094565246013,6094565246036) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (19489493/33554432:ℚ) (4226969635264,4226969635292) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (34169557/33554432:ℚ) (10292111749573,10292111749578) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (27878101/33554432:ℚ) (7454724389448,7454724389465) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw769,pw3,![pw793,pw794,pw795,pw796]⟩

private def shift_111100100 : Fin 3 → ℚ := ![(24555813/8388608:ℚ), (-3216499/1048576:ℚ), (-3550411/1048576:ℚ)]

private def mixed_111100100 : ℚ := (679415/131072:ℚ)

private def form_111100100 : CornerBilinear := cornerBilinearOf 0 shift_111100100 mixed_111100100

private theorem check_111100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100100) (cross:=mixed_111100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100100) (ps:=profiles) box_111100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt186 pt187 pt194 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw74,pw21,pw19] (by decide +kernel) (gx:=gap58Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_111100101 : RayRectangle := box_11110010.half false true

private def pw797 := cornerPower qLo qHi (3093989/4194304:ℚ) (6173923578543,6173923578566) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (2673179/4194304:ℚ) (4897008206347,4897008206374) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (4246043/4194304:ℚ) (10196217863126,10196217863130) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (3721755/4194304:ℚ) (8274108849871,8274108849884) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw50,pw3,![pw797,pw798,pw799,pw800]⟩

private def shift_111100101 : Fin 3 → ℚ := ![(731415/262144:ℚ), (-2960825/1048576:ℚ), (-6698369/2097152:ℚ)]

private def mixed_111100101 : ℚ := (317349/65536:ℚ)

private def form_111100101 : CornerBilinear := cornerBilinearOf 0 shift_111100101 mixed_111100101

private theorem check_111100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100101) (cross:=mixed_111100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100101) (ps:=profiles) box_111100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt194 pt195 pt192 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw319,pw21,pw48] (by decide +kernel) (gx:=gap59Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private theorem check_11110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110010 :=
  adaptiveCornerCheck_split box_11110010 false check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half false true

private def box_111100110 : RayRectangle := box_11110011.half true false

private def pw801 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (11763213/16777216:ℚ) (5696503850502,5696503850527) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (10256883/16777216:ℚ) (4584441024054,4584441024081) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (16548339/16777216:ℚ) (9784641698399,9784641698404) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (15499763/16777216:ℚ) (8820342939336,8820342939347) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw50,pw801,![pw802,pw803,pw804,pw805]⟩

private def pw806 := cornerPower qLo qHi (25516361/33554432:ℚ) (6478859785368,6478859785390) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (22718135/33554432:ℚ) (5389437808467,5389437808493) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (31106743/33554432:ℚ) (8868743674561,8868743674571) (by decide +kernel)

private def pw809 := cornerPower qLo qHi (33203895/33554432:ℚ) (9834928530607,9834928530612) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw3,pw801,![pw806,pw807,pw808,pw809]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw59.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw59 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100110 : Fin 3 → ℚ := ![(26508475/16777216:ℚ), (-116479/131072:ℚ), (-535167/524288:ℚ)]

private def mixed_111100110 : ℚ := (179171/131072:ℚ)

private def form_111100110 : CornerBilinear := cornerBilinearOf 0 shift_111100110 mixed_111100110

private theorem check_111100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100110) (cross:=mixed_111100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100110) (ps:=profiles) box_111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt192 pt197 pt193 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw60,pw22,pw21] (by decide +kernel) (gx:=gap57Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_111100111 : RayRectangle := box_11110011.half true true

private def pw810 := cornerPower qLo qHi (26452459/33554432:ℚ) (6859603037974,6859603037995) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (23879189/33554432:ℚ) (5832476326177,5832476326201) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (32267797/33554432:ℚ) (9399103340525,9399103340531) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw810,pw811,pw812,pw812]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw60.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100111 : Fin 3 → ℚ := ![(32597151/16777216:ℚ), (-3076051/2097152:ℚ), (-811925/524288:ℚ)]

private def mixed_111100111 : ℚ := (72347/32768:ℚ)

private def form_111100111 : CornerBilinear := cornerBilinearOf 0 shift_111100111 mixed_111100111

private theorem check_111100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100111) (cross:=mixed_111100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100111) (ps:=profiles) box_111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt197 pt196 pt198 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw47,pw92,pw21,pw22] (by decide +kernel) (gx:=gap57Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private theorem check_11110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110011 :=
  adaptiveCornerCheck_split box_11110011 true check_111100110 check_111100111

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw813 := cornerPower qLo qHi (1920135/2097152:ℚ) (8695586434529,8695586434540) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (1749881/2097152:ℚ) (7505645353750,7505645353767) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (2274169/2097152:ℚ) (11370493386673,11370493386686) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw813,pw814,pw814,pw815]⟩

private def shift_111101 : Fin 3 → ℚ := ![(15125289/16777216:ℚ), (-339091/4194304:ℚ), (197161/4194304:ℚ)]

private def mixed_111101 : ℚ := (43949/524288:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 0 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt177 pt199 pt178 pt200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw61,pw48,pw75] (by decide +kernel) (gx:=gap55Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw816 := cornerPower qLo qHi (30974453/33554432:ℚ) (8809038397961,8809038397972) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (23551499/33554432:ℚ) (5706129123653,5706129123677) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (36134411/33554432:ℚ) (11245789982948,11245789982960) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw50,pw0,![pw816,pw817,pw818,pw817]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(-6058309/8388608:ℚ), (6659061/2097152:ℚ), (194519/131072:ℚ)]

private def mixed_1111100 : ℚ := (-1650569/524288:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 0 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt187 pt188 pt196 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw92,pw168,pw182] (by decide +kernel) (gx:=gap56Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def box_111110100 : RayRectangle := box_11111010.half false false

private def pw819 := cornerPower qLo qHi (28489019/33554432:ℚ) (7715301751591,7715301751607) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (21842629/33554432:ℚ) (5063976651161,5063976651187) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (34425541/33554432:ℚ) (10414586492850,10414586492856) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (26036933/33554432:ℚ) (6689604251343,6689604251364) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw50,pw7,![pw819,pw820,pw821,pw822]⟩

private def pw823 := cornerPower qLo qHi (6394631/8388608:ℚ) (6503894349793,6503894349815) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (5663993/8388608:ℚ) (5366083129315,5366083129341) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (8285433/8388608:ℚ) (9805761299736,9805761299740) (by decide +kernel)

private def pw826 := cornerPower qLo qHi (7761145/8388608:ℚ) (8840669659111,8840669659121) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw801,pw3,![pw823,pw824,pw825,pw826]⟩

private def pw827 := cornerPower qLo qHi (7173373/8388608:ℚ) (7803252634172,7803252634188) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (5933827/8388608:ℚ) (5776874484807,5776874484831) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (8555267/8388608:ℚ) (10316714039029,10316714039034) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (6982403/8388608:ℚ) (7476567875873,7476567875890) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw801,pw7,![pw827,pw828,pw829,pw830]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw18.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110100 : Fin 3 → ℚ := ![(30021203/8388608:ℚ), (-1755435/524288:ℚ), (-7861345/2097152:ℚ)]

private def mixed_111110100 : ℚ := (622139/131072:ℚ)

private def form_111110100 : CornerBilinear := cornerBilinearOf 0 shift_111110100 mixed_111110100

private theorem check_111110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110100) (cross:=mixed_111110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110100) (ps:=profiles) box_111110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt196 pt202 pt203 pt204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw92,pw21,pw19] (by decide +kernel) (gx:=gap60Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_111110101 : RayRectangle := box_11111010.half false true

private def pw831 := cornerPower qLo qHi (28909113/33554432:ℚ) (7896396617305,7896396617321) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (25616839/33554432:ℚ) (6519342483175,6519342483196) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (34005447/33554432:ℚ) (10213875454047,10213875454051) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (29811143/33554432:ℚ) (8290457041293,8290457041307) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw831,pw832,pw833,pw834]⟩

private def shift_111110101 : Fin 3 → ℚ := ![(62950509/16777216:ℚ), (-3775243/1048576:ℚ), (-4129635/1048576:ℚ)]

private def mixed_111110101 : ℚ := (329157/65536:ℚ)

private def form_111110101 : CornerBilinear := cornerBilinearOf 0 shift_111110101 mixed_111110101

private theorem check_111110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110101) (cross:=mixed_111110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110101) (ps:=profiles) box_111110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt203 pt204 pt199 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw39,pw21,pw48] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_11111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_split box_11111010 false check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half true true

private def pw835 := cornerPower qLo qHi (16312049/16777216:ℚ) (9564128948587,9564128948593) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (13048079/16777216:ℚ) (6713737923458,6713737923479) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (17242383/16777216:ℚ) (10442998619306,10442998619312) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw835,pw836,pw837,pw836]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111011 : Fin 3 → ℚ := ![(-8811895/4194304:ℚ), (10283915/2097152:ℚ), (5759473/2097152:ℚ)]

private def mixed_11111011 : ℚ := (-1229551/262144:ℚ)

private def form_11111011 : CornerBilinear := cornerBilinearOf 0 shift_11111011 mixed_11111011

private theorem check_11111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111011) (cross:=mixed_11111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111011) (ps:=profiles) box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt202 pt201 pt205 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw39,pw20,pw182] (by decide +kernel) (gx:=gap57Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_1111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 true check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw838 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (863273/1048576:ℚ) (7347627564730,7347627564749) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (775127/1048576:ℚ) (6194554087032,6194554087055) (by decide +kernel)

private def pw841 := cornerPower qLo qHi (1037271/1048576:ℚ) (9829660270698,9829660270703) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (971735/1048576:ℚ) (8863672720420,8863672720430) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw3,pw838,![pw839,pw840,pw841,pw842]⟩

private def pw843 := cornerPower qLo qHi (28559755/33554432:ℚ) (7745686110403,7745686110420) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (25966197/33554432:ℚ) (6660822001937,6660822001959) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (30160501/33554432:ℚ) (8444972941599,8444972941612) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (34354805/33554432:ℚ) (10380689623256,10380689623262) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw843,pw844,pw845,pw846]⟩

private def pw847 := cornerPower qLo qHi (7399937/8388608:ℚ) (8197472449893,8197472449906) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (6755839/8388608:ℚ) (7095723926178,7095723926197) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (7804415/8388608:ℚ) (8918917490666,8918917490675) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (8328703/8388608:ℚ) (9887050785740,9887050785744) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw7,pw838,![pw847,pw848,pw849,pw850]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw18.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111000 : Fin 3 → ℚ := ![(26560305/16777216:ℚ), (-99847/131072:ℚ), (-917405/1048576:ℚ)]

private def mixed_111111000 : ℚ := (33071/32768:ℚ)

private def form_111111000 : CornerBilinear := cornerBilinearOf 0 shift_111111000 mixed_111111000

private theorem check_111111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111000) (cross:=mixed_111111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111000) (ps:=profiles) box_111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt199 pt207 pt208 pt209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw47,pw22,pw21] (by decide +kernel) (gx:=gap62Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pw851 := cornerPower qLo qHi (30583769/33554432:ℚ) (8633585098737,8633585098748) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (28136487/33554432:ℚ) (7564531530419,7564531530436) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (32330791/33554432:ℚ) (9428202679655,9428202679662) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw851,pw852,pw853,pw853]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw47.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw47 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111001 : Fin 3 → ℚ := ![(41127221/16777216:ℚ), (-472811/262144:ℚ), (-2037937/1048576:ℚ)]

private def mixed_111111001 : ℚ := (75089/32768:ℚ)

private def form_111111001 : CornerBilinear := cornerBilinearOf 0 shift_111111001 mixed_111111001

private theorem check_111111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111001) (cross:=mixed_111111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111001) (ps:=profiles) box_111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt207 pt205 pt209 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw61,pw21,pw22] (by decide +kernel) (gx:=gap62Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private theorem check_11111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw854 := cornerPower qLo qHi (32628343/33554432:ℚ) (9566101462719,9566101462725) (by decide +kernel)

private def pw855 := cornerPower qLo qHi (30286217/33554432:ℚ) (8500832576305,8500832576317) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (34480521/33554432:ℚ) (10440961206711,10440961206717) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw854,pw855,pw855,pw856]⟩

private def shift_11111101 : Fin 3 → ℚ := ![(10223641/8388608:ℚ), (-772239/2097152:ℚ), (-751679/2097152:ℚ)]

private def mixed_11111101 : ℚ := (117831/262144:ℚ)

private def form_11111101 : CornerBilinear := cornerBilinearOf 0 shift_11111101 mixed_11111101

private theorem check_11111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111101) (cross:=mixed_11111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111101) (ps:=profiles) box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt208 pt210 pt200 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw182,pw48,pw20] (by decide +kernel) (gx:=gap63Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_1111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half false false

private def pw857 := cornerPower qLo qHi (1854115/2097152:ℚ) (8226502198966,8226502198980) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (1684829/2097152:ℚ) (7068237743284,7068237743303) (by decide +kernel)

private def pw859 := cornerPower qLo qHi (2078045/2097152:ℚ) (9855980507296,9855980507300) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (1946973/2097152:ℚ) (8889007891098,8889007891108) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw838,pw7,![pw857,pw858,pw859,pw860]⟩

private def pw861 := cornerPower qLo qHi (32841939/33554432:ℚ) (9665546258583,9665546258589) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (27975469/33554432:ℚ) (7496033595676,7496033595693) (by decide +kernel)

private def pw863 := cornerPower qLo qHi (34266925/33554432:ℚ) (10338634143181,10338634143187) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw838,pw0,![pw861,pw862,pw863,pw862]⟩

private def shift_111111100 : Fin 3 → ℚ := ![(34110073/8388608:ℚ), (-3480353/1048576:ℚ), (-8084465/2097152:ℚ)]

private def mixed_111111100 : ℚ := (269443/65536:ℚ)

private def form_111111100 : CornerBilinear := cornerBilinearOf 0 shift_111111100 mixed_111111100

private theorem check_111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111100) (cross:=mixed_111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111100) (ps:=profiles) box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt205 pt206 pt212 pt213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw61,pw21,pw19] (by decide +kernel) (gx:=gap64Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_111111101 : RayRectangle := box_11111110.half false true

private def box_1111111010 : RayRectangle := box_111111101.half true false

private def pw864 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (30989081/33554432:ℚ) (8815633002854,8815633002865) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (27731175/33554432:ℚ) (7392549417852,7392549417870) (by decide +kernel)

private def pw867 := cornerPower qLo qHi (34022631/33554432:ℚ) (10222057266210,10222057266214) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (29828327/33554432:ℚ) (8298032628618,8298032628631) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw838,pw864,![pw865,pw866,pw867,pw868]⟩

private def pw869 := cornerPower qLo qHi (495351/524288:ℚ) (9139444082166,9139444082174) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (454921/524288:ℚ) (7985691491745,7985691491760) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (520457/524288:ℚ) (9884433722029,9884433722033) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (487689/524288:ℚ) (8916398101415,8916398101425) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw7,pw864,![pw869,pw870,pw871,pw872]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw16.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111111010 : Fin 3 → ℚ := ![(54797199/16777216:ℚ), (-2732997/1048576:ℚ), (-2933763/1048576:ℚ)]

private def mixed_1111111010 : ℚ := (102273/32768:ℚ)

private def form_1111111010 : CornerBilinear := cornerBilinearOf 0 shift_1111111010 mixed_1111111010

private theorem check_1111111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111010) (cross:=mixed_1111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111010) (ps:=profiles) box_1111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt212 pt214 pt210 pt215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw16,pw21,pw48] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_1111111011 : RayRectangle := box_111111101.half true true

private def pw873 := cornerPower qLo qHi (8267451/8388608:ℚ) (9772052193186,9772052193190) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (7461189/8388608:ℚ) (8305277760833,8305277760846) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (8509765/8388608:ℚ) (10229881861157,10229881861161) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw873,pw874,pw875,pw874]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw19.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111111011 : Fin 3 → ℚ := ![(58765497/8388608:ℚ), (-6947577/1048576:ℚ), (-444751/65536:ℚ)]

private def mixed_1111111011 : ℚ := (242759/32768:ℚ)

private def form_1111111011 : CornerBilinear := cornerBilinearOf 0 shift_1111111011 mixed_1111111011

private theorem check_1111111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111011) (cross:=mixed_1111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111011) (ps:=profiles) box_1111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt214 pt213 pt215 pt216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw182,pw21,pw19] (by decide +kernel) (gx:=gap65Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private theorem check_111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111101 :=
  adaptiveCornerCheck_split box_111111101 true check_1111111010 check_1111111011

private theorem check_11111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_split box_11111110 false check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def pw876 := cornerPower qLo qHi (33665493/33554432:ℚ) (10052511051437,10052511051440) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (31346219/33554432:ℚ) (8977202351627,8977202351636) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (33443371/33554432:ℚ) (9947590519770,9947590519773) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw0,pw864,![pw876,pw877,pw877,pw878]⟩

private def shift_111111110 : Fin 3 → ℚ := ![(24158605/16777216:ℚ), (-272263/524288:ℚ), (-320467/524288:ℚ)]

private def mixed_111111110 : ℚ := (81545/131072:ℚ)

private def form_111111110 : CornerBilinear := cornerBilinearOf 0 shift_111111110 mixed_111111110

private theorem check_111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111110) (cross:=mixed_111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111110) (ps:=profiles) box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt210 pt215 pt211 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw19,pw22,pw21] (by decide +kernel) (gx:=gap63Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_111111111 : RayRectangle := box_11111111.half true true

private def pw879 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw879,pw880,pw880,pw880]⟩

private def shift_111111111 : Fin 3 → ℚ := ![(13532365/4194304:ℚ), (-151181/65536:ℚ), (-2638991/1048576:ℚ)]

private def mixed_111111111 : ℚ := (331461/131072:ℚ)

private def form_111111111 : CornerBilinear := cornerBilinearOf 0 shift_111111111 mixed_111111111

private theorem check_111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111111) (cross:=mixed_111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111111) (ps:=profiles) box_111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt215 pt216 pt217 pt218 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw48,pw21,pw22] (by decide +kernel) (gx:=gap63Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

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
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (71/160:ℚ), (9/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (61/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)], ![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(42842083/500000000:ℚ), (14043903/31250000:ℚ), (232455469/500000000:ℚ)], ![(85927197/1000000000:ℚ), (446790231/1000000000:ℚ), (116820643/250000000:ℚ)], ![(18158233/250000000:ℚ), (460939829/1000000000:ℚ), (466427239/1000000000:ℚ)], ![(59765143/1000000000:ℚ), (18854153/40000000:ℚ), (58610129/125000000:ℚ)], ![(59823647/1000000000:ℚ), (471973951/1000000000:ℚ), (234101201/500000000:ℚ)], ![(26494981/500000000:ℚ), (118871339/250000000:ℚ), (235762341/500000000:ℚ)], ![(72637531/1000000000:ℚ), (226899683/500000000:ℚ), (473563103/1000000000:ℚ)], ![(65887331/1000000000:ℚ), (455527233/1000000000:ℚ), (119646359/250000000:ℚ)], ![(66042739/1000000000:ℚ), (451590643/1000000000:ℚ), (241183309/500000000:ℚ)], ![(13248541/250000000:ℚ), (461561989/1000000000:ℚ), (485443847/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamThinStrip111011Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (71/160:ℚ), (9/160:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (71/160:ℚ), (61/800:ℚ), (1/100:ℚ)], ![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (1/20:ℚ), (1/100:ℚ)], ![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(42842083/500000000:ℚ), (14043903/31250000:ℚ), (232455469/500000000:ℚ)], ![(85927197/1000000000:ℚ), (446790231/1000000000:ℚ), (116820643/250000000:ℚ)], ![(18158233/250000000:ℚ), (460939829/1000000000:ℚ), (466427239/1000000000:ℚ)], ![(59765143/1000000000:ℚ), (18854153/40000000:ℚ), (58610129/125000000:ℚ)], ![(59823647/1000000000:ℚ), (471973951/1000000000:ℚ), (234101201/500000000:ℚ)], ![(26494981/500000000:ℚ), (118871339/250000000:ℚ), (235762341/500000000:ℚ)], ![(72637531/1000000000:ℚ), (226899683/500000000:ℚ), (473563103/1000000000:ℚ)], ![(65887331/1000000000:ℚ), (455527233/1000000000:ℚ), (119646359/250000000:ℚ)], ![(66042739/1000000000:ℚ), (451590643/1000000000:ℚ), (241183309/500000000:ℚ)], ![(13248541/250000000:ℚ), (461561989/1000000000:ℚ), (485443847/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamThinStrip111011Chart0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

