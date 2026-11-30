-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:27:56.968353+00:00
-- url     : https://prove2.me/submissions/1d23d432-3bc3-480f-9f7b-02fa7bedfaea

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

namespace HlawkaSeamLowStrip110Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(19/40:ℚ), (87/400:ℚ), (87/400:ℚ), (9/100:ℚ)],![(298887871/1000000000:ℚ), (60134169/200000000:ℚ), (100110321/250000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (99/400:ℚ), (99/400:ℚ), (3/100:ℚ)],![(273572201/1000000000:ℚ), (270607699/1000000000:ℚ), (4558201/10000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (27/80:ℚ), (39/400:ℚ), (9/100:ℚ)],![(179692549/1000000000:ℚ), (26306309/62500000:ℚ), (399406507/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (27/80:ℚ), (63/400:ℚ), (3/100:ℚ)],![(182946937/1000000000:ℚ), (361546189/1000000000:ℚ), (227753437/500000000:ℚ)]⟩,
  ⟨![(193/400:ℚ), (27/80:ℚ), (9/100:ℚ), (9/100:ℚ)],![(175301353/1000000000:ℚ), (210945103/500000000:ℚ), (402808441/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)],![(294235591/1000000000:ℚ), (293917211/1000000000:ℚ), (205923599/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)],![(13254459/50000000:ℚ), (265114047/1000000000:ℚ), (469796773/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)],![(44175909/250000000:ℚ), (82378231/200000000:ℚ), (411405209/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (69/800:ℚ), (69/800:ℚ)],![(84668467/500000000:ℚ), (10384459/25000000:ℚ), (207642353/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (57/400:ℚ), (3/100:ℚ)],![(21157651/125000000:ℚ), (360768399/1000000000:ℚ), (469970393/1000000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (4362071/16777216:ℚ) (1182371302500,1182371302520) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (29192361/16777216:ℚ) (24058118503836,24058118503981) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (2940033/33554432:ℚ) (210894045876,210894045885) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19717249/33554432:ℚ) (4305528806704,4305528806731) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (47391615/33554432:ℚ) (17284932586603,17284932586670) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (205537/4194304:ℚ) (83958338930,83958338936) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (3988767/4194304:ℚ) (9234516433740,9234516433748) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (4399841/4194304:ℚ) (10787750391816,10787750391825) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (694669/16777216:ℚ) (64281917834,64281917839) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (7693939/16777216:ℚ) (2906547414867,2906547414894) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (9083277/16777216:ℚ) (3781319835078,3781319835105) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (16082547/16777216:ℚ) (9351732120482,9351732120489) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (4/7:ℚ) (7927387655248,7927387655298) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(949895/1048576:ℚ), (3088561/4194304:ℚ), (2677487/4194304:ℚ)]

private def mixed_000 : ℚ := (2750475/8388608:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 1 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw7,pw0,pw0,pw7]⟩

private def pw21 := cornerPower qLo qHi (810599/33554432:ℚ) (27365580608,27365580612) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (17587815/33554432:ℚ) (3592177477005,3592177477033) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (32743833/33554432:ℚ) (9619823501995,9619823502000) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw21,pw22,pw23,pw22]⟩

private def pw24 := cornerPower qLo qHi (1733431/33554432:ℚ) (91285452691,91285452697) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (31821001/33554432:ℚ) (9193665906483,9193665906492) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (18510647/33554432:ℚ) (3895465327102,3895465327130) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (15043785/33554432:ℚ) (2804209900974,2804209901001) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw24,pw25,pw26,pw27]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(6655177/8388608:ℚ), (6655177/8388608:ℚ), (6240581/8388608:ℚ)]

private def mixed_0010 : ℚ := (396003/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 1 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw32 := cornerPower qLo qHi (132149/33554432:ℚ) (1544055287,1544055290) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (25033675/33554432:ℚ) (6285686244613,6285686244636) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (25297973/33554432:ℚ) (6391192453090,6391192453112) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (16645067/33554432:ℚ) (3291815091848,3291815091876) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (1778707/16777216:ℚ) (285279791773,285279791783) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (10804205/16777216:ℚ) (4978181715332,4978181715358) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (5973011/16777216:ℚ) (1945817871710,1945817871735) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (14998509/16777216:ℚ) (8372535731209,8372535731222) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw41.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(3738015/8388608:ℚ), (5525863/8388608:ℚ), (506557/1048576:ℚ)]

private def mixed_00110 : ℚ := (-76583/131072:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw29,pw44] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw45 := cornerPower qLo qHi (946953/33554432:ℚ) (35012657578,35012657583) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (24218871/33554432:ℚ) (5964522119495,5964522119518) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (17724169/33554432:ℚ) (3636417503982,3636417504009) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw45,pw46,pw47,pw46]⟩

private def pw48 := cornerPower qLo qHi (3312857/33554432:ℚ) (254826971337,254826971346) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (30241575/33554432:ℚ) (8480981148128,8480981148140) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (11701465/33554432:ℚ) (1883060854483,1883060854507) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (21852967/33554432:ℚ) (5067775940910,5067775940936) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw48,pw49,pw50,pw51]⟩

private def gap4Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(1307439/2097152:ℚ), (11884933/16777216:ℚ), (531889/2097152:ℚ)]

private def mixed_001110 : ℚ := (-382311/524288:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 1 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw44,pw52,pw43] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half false true

private def pw53 := cornerPower qLo qHi (2590799/16777216:ℚ) (517775903276,517775903290) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (14186417/16777216:ℚ) (7665490684792,7665490684809) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw53,pw54,pw53,pw54]⟩

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_001111 : Fin 3 → ℚ := ![(2325563/4194304:ℚ), (5797809/8388608:ℚ), (321265/524288:ℚ)]

private def mixed_001111 : ℚ := (92715/131072:ℚ)

private def form_001111 : CornerBilinear := cornerBilinearOf 1 shift_001111 mixed_001111

private theorem check_001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111) (cross:=mixed_001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111) (ps:=profiles) box_001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw56,pw31,pw56] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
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

private def pw57 := cornerPower qLo qHi (630659/16777216:ℚ) (55150167547,55150167552) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (32923773/16777216:ℚ) (29111239648368,29111239648580) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw57,pw57,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (11545005/33554432:ℚ) (1843310453447,1843310453471) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (5232211/33554432:ℚ) (525814800844,525814800858) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (55563859/33554432:ℚ) (22242016714432,22242016714554) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw59,pw60,pw60,pw61]⟩

private def gap5Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw62 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(-78563/2097152:ℚ), (3088561/4194304:ℚ), (2677487/4194304:ℚ)]

private def mixed_010 : ℚ := (-7250053/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw63,pw44,pw64] (by decide +kernel) (gx:=gap5Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw65 := cornerPower qLo qHi (74141/524288:ℚ) (450356217752,450356217764) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (188003/524288:ℚ) (1968110862639,1968110862663) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (712291/524288:ℚ) (16253195495872,16253195495928) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw65,pw66,pw65,pw67]⟩

private def pw68 := cornerPower qLo qHi (1760633/4194304:ℚ) (2526290540118,2526290540145) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2433671/4194304:ℚ) (4220053678595,4220053678623) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (336519/4194304:ℚ) (183415205593,183415205601) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (4530823/4194304:ℚ) (11301172193720,11301172193732) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw68,pw69,pw70,pw71]⟩

private def gap6Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_0110 : Fin 3 → ℚ := ![(-257429/4194304:ℚ), (5797809/8388608:ℚ), (1149087/2097152:ℚ)]

private def mixed_0110 : ℚ := (-1386945/1048576:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 1 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw73,pw74,pw75] (by decide +kernel) (gx:=gap6Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def pw76 := cornerPower qLo qHi (617927/1048576:ℚ) (4325070262066,4325070262094) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (430649/1048576:ℚ) (2440334093040,2440334093066) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (1479225/1048576:ℚ) (17252331767957,17252331768024) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw76,pw77,pw77,pw78]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(337501/1048576:ℚ), (523797/1048576:ℚ), (-2062813/8388608:ℚ)]

private def mixed_0111 : ℚ := (1111381/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt13 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw18,pw72,pw79] (by decide +kernel) (gx:=gap7Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def pw80 := cornerPower qLo qHi (6948839/33554432:ℚ) (824409486662,824409486679) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (34994201/33554432:ℚ) (10688568074365,10688568074373) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (32114663/33554432:ℚ) (9328503439003,9328503439010) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw80,pw81,pw82,pw80]⟩

private def pw83 := cornerPower qLo qHi (8347743/33554432:ℚ) (1102544314925,1102544314945) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (33595297/33554432:ℚ) (10019309687584,10019309687587) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (16736351/33554432:ℚ) (3320473962099,3320473962126) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (8429473/33554432:ℚ) (1119702354441,1119702354461) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw83,pw84,pw85,pw86]⟩

private def gap8Cap : ℚ := 4*(pw40.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw40 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10000 : Fin 3 → ℚ := ![(6655177/8388608:ℚ), (6655177/8388608:ℚ), (-2085481/4194304:ℚ)]

private def mixed_10000 : ℚ := (334527/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 1 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt17 pt6 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw20,pw29,pw63] (by decide +kernel) (gx:=gap1Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw87 := cornerPower qLo qHi (9777675/33554432:ℚ) (1416543532253,1416543532275) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (40553973/33554432:ℚ) (13502565336098,13502565336129) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (26554891/33554432:ℚ) (6901751225993,6901751226013) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw87,pw88,pw89,pw87]⟩

private def pw90 := cornerPower qLo qHi (3297033/8388608:ℚ) (2276104186231,2276104186257) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (9285879/8388608:ℚ) (11747605130212,11747605130227) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (897271/8388608:ℚ) (289315610266,289315610275) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw90,pw91,pw90,pw92]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw41.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(9001257/8388608:ℚ), (13882511/16777216:ℚ), (-1328819/2097152:ℚ)]

private def mixed_10001 : ℚ := (-2011553/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 1 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw94,pw44,pw95] (by decide +kernel) (gx:=gap1Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw96 := cornerPower qLo qHi (8365343/33554432:ℚ) (1106230917248,1106230917268) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (33577697/33554432:ℚ) (10010991582169,10010991582172) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (16800481/33554432:ℚ) (3340662540054,3340662540081) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw96,pw97,pw96,pw98]⟩

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(1307439/2097152:ℚ), (11884933/16777216:ℚ), (175911/1048576:ℚ)]

private def mixed_100100 : ℚ := (780913/524288:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 1 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt18 pt10 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw99,pw74,pw100] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw101 := cornerPower qLo qHi (2406511/16777216:ℚ) (460627999627,460627999640) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (16467857/16777216:ℚ) (9709325282833,9709325282838) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (4503663/16777216:ℚ) (1243776398744,1243776398765) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (10176401/16777216:ℚ) (4527557066390,4527557066417) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw40,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (537883/4194304:ℚ) (385707151893,385707151905) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (3656421/4194304:ℚ) (8045079770680,8045079770695) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1062171/4194304:ℚ) (1134030161288,1134030161307) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (3132133/4194304:ℚ) (6294996838439,6294996838462) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw40,pw7,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (2999075/16777216:ℚ) (652937958541,652937958556) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (15875293/16777216:ℚ) (9161442029126,9161442029134) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (11680989/16777216:ℚ) (5633522731389,5633522731414) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw40,pw40,![pw109,pw110,pw109,pw111]⟩

private def pw112 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw42.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := 4*(pw112.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw112 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(1106945/2097152:ℚ), (11483945/16777216:ℚ), (207145/2097152:ℚ)]

private def mixed_10010100 : ℚ := (-194921/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 1 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw29,pw62,pw43] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def pw114 := cornerPower qLo qHi (7414645/33554432:ℚ) (913701280012,913701280030) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (30334091/33554432:ℚ) (8522140240192,8522140240204) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (3220341/33554432:ℚ) (243640252302,243640252312) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (26139787/33554432:ℚ) (6731536871058,6731536871079) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw7,pw40,![pw114,pw115,pw116,pw117]⟩

private def gap12Cap : ℚ := 4*(pw112.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw112 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101 : Fin 3 → ℚ := ![(609309/1048576:ℚ), (5797809/8388608:ℚ), (-135895/2097152:ℚ)]

private def mixed_10010101 : ℚ := (-537961/262144:ℚ)

private def form_10010101 : CornerBilinear := cornerBilinearOf 1 shift_10010101 mixed_10010101

private theorem check_10010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101) (cross:=mixed_10010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101) (ps:=profiles) box_10010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt11 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw44,pw17,pw73] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_1001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw118 := cornerPower qLo qHi (4185811/16777216:ℚ) (1107547253484,1107547253503) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (16785709/16777216:ℚ) (10008024620671,10008024620674) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (2088659/16777216:ℚ) (367995874416,367995874427) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (10494253/16777216:ℚ) (4753732956956,4753732956983) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw40,pw15,![pw118,pw119,pw120,pw121]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw42.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(-266825/2097152:ℚ), (10788561/16777216:ℚ), (902529/2097152:ℚ)]

private def mixed_10010110 : ℚ := (1178849/262144:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 1 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt21 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw99,pw17,pw122] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def pw123 := cornerPower qLo qHi (9682695/33554432:ℚ) (1394796091180,1394796091201) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (32260345/33554432:ℚ) (9395663172861,9395663172868) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (1294087/33554432:ℚ) (57438295654,57438295659) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (23871737/33554432:ℚ) (5829591726133,5829591726157) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw123,pw124,pw125,pw126]⟩

private def shift_10010111 : Fin 3 → ℚ := ![(575235/2097152:ℚ), (11630621/16777216:ℚ), (-85449/1048576:ℚ)]

private def mixed_10010111 : ℚ := (52711/131072:ℚ)

private def form_10010111 : CornerBilinear := cornerBilinearOf 1 shift_10010111 mixed_10010111

private theorem check_10010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111) (cross:=mixed_10010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111) (ps:=profiles) box_10010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw99,pw113,pw52] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw127 := cornerPower qLo qHi (15072995/33554432:ℚ) (2812844664509,2812844664536) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (35258653/33554432:ℚ) (10816874128977,10816874128986) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (6684387/33554432:ℚ) (775238461116,775238461133) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (10092829/33554432:ℚ) (1489589001985,1489589002007) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(6043967/4194304:ℚ), (4242297/4194304:ℚ), (-4380611/4194304:ℚ)]

private def mixed_100110 : ℚ := (-1867263/1048576:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt21 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw131,pw16,pw31] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw132 := cornerPower qLo qHi (16178391/33554432:ℚ) (3146739529749,3146739529776) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (34153257/33554432:ℚ) (10284331184519,10284331184524) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (3595479/33554432:ℚ) (290133084359,290133084369) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (13181737/33554432:ℚ) (2274355117846,2274355117872) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw40,pw3,![pw132,pw133,pw134,pw135]⟩

private def shift_1001110 : Fin 3 → ℚ := ![(1594995/1048576:ℚ), (17305201/16777216:ℚ), (-2355791/2097152:ℚ)]

private def mixed_1001110 : ℚ := (-1099117/524288:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 1 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt28 pt26 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw20,pw41,pw100] (by decide +kernel) (gx:=gap10Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def pw136 := cornerPower qLo qHi (8404601/16777216:ℚ) (3343411460024,3343411460052) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (16761223/16777216:ℚ) (9984895445712,9984895445715) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (15993/16777216:ℚ) (162990086,162990089) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (8372615/16777216:ℚ) (3323266439900,3323266439928) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw136,pw137,pw138,pw139]⟩

private def shift_1001111 : Fin 3 → ℚ := ![(105817/2097152:ℚ), (3555257/4194304:ℚ), (-2932203/4194304:ℚ)]

private def mixed_1001111 : ℚ := (340131/262144:ℚ)

private def form_1001111 : CornerBilinear := cornerBilinearOf 1 shift_1001111 mixed_1001111

private theorem check_1001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001111) (cross:=mixed_1001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001111) (ps:=profiles) box_1001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt29 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw99,pw42,pw122] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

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

private def pw140 := cornerPower qLo qHi (16102345/33554432:ℚ) (3123328367888,3123328367915) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (51006519/33554432:ℚ) (19420764112612,19420764112701) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw140,pw141,pw140,pw140]⟩

private def pw142 := cornerPower qLo qHi (20549937/33554432:ℚ) (4597259735212,4597259735239) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (46558927/33554432:ℚ) (16806055125861,16806055125923) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (3772721/33554432:ℚ) (313126407246,313126407257) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw142,pw143,pw144,pw144]⟩

private def pw145 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def pw147 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(3007643/4194304:ℚ), (8577567/16777216:ℚ), (-2583/2097152:ℚ)]

private def mixed_1010 : ℚ := (-1037135/4194304:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt31 pt20 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw146,pw147,pw16] (by decide +kernel) (gx:=gap1Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw148 := cornerPower qLo qHi (12425167/16777216:ℚ) (6212879025398,6212879025421) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (21129265/16777216:ℚ) (14413085635203,14413085635242) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (157745/16777216:ℚ) (6132740620,6132740623) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw148,pw149,pw150,pw150]⟩

private def pw151 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_10110 : Fin 3 → ℚ := ![(4724975/4194304:ℚ), (12012231/16777216:ℚ), (-3804265/8388608:ℚ)]

private def mixed_10110 : ℚ := (-1207767/1048576:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 1 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt32 pt28 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw151,pw93,pw95] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw152 := cornerPower qLo qHi (14170995/16777216:ℚ) (7652287192991,7652287193008) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (19383437/16777216:ℚ) (12571711635499,12571711635522) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (2606221/16777216:ℚ) (522669437662,522669437676) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw152,pw153,pw154,pw154]⟩

private def pw155 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw156 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_10111 : Fin 3 → ℚ := ![(2106773/2097152:ℚ), (5750401/8388608:ℚ), (-786045/2097152:ℚ)]

private def mixed_10111 : ℚ := (-1755449/2097152:ℚ)

private def form_10111 : CornerBilinear := cornerBilinearOf 1 shift_10111 mixed_10111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111) (cross:=mixed_10111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111) (ps:=profiles) box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt33 pt30 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw155,pw156,pw16] (by decide +kernel) (gx:=gap4Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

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

private def pw157 := cornerPower qLo qHi (4725447/16777216:ℚ) (1342244369817,1342244369838) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (12051769/16777216:ℚ) (5919566020311,5919566020335) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (531143/16777216:ℚ) (42008324788,42008324792) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (16246073/16777216:ℚ) (9502890028042,9502890028048) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (12324559/33554432:ℚ) (2044444773670,2044444773694) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (25424177/33554432:ℚ) (6441800673254,6441800673276) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (258353/33554432:ℚ) (4468112397,4468112400) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (29618481/33554432:ℚ) (8205696744370,8205696744384) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw15,pw40,![pw161,pw162,pw163,pw164]⟩

private def shift_1100000 : Fin 3 → ℚ := ![(-4687/262144:ℚ), (5797809/8388608:ℚ), (-135895/2097152:ℚ)]

private def mixed_1100000 : ℚ := (-320309/262144:ℚ)

private def form_1100000 : CornerBilinear := cornerBilinearOf 1 shift_1100000 mixed_1100000

private theorem check_1100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000) (cross:=mixed_1100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000) (ps:=profiles) box_1100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt25 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw62,pw56,pw55,pw44] (by decide +kernel) (gx:=gap8Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1100001 : RayRectangle := box_110000.half true true

private def pw165 := cornerPower qLo qHi (7078799/16777216:ℚ) (2546941405976,2546941406002) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (13892721/16777216:ℚ) (7415491308335,7415491308353) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (1309809/16777216:ℚ) (175644731944,175644731952) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw165,pw166,pw167,pw166]⟩

private def shift_1100001 : Fin 3 → ℚ := ![(-1150621/4194304:ℚ), (11630621/16777216:ℚ), (-85449/1048576:ℚ)]

private def mixed_1100001 : ℚ := (435011/524288:ℚ)

private def form_1100001 : CornerBilinear := cornerBilinearOf 1 shift_1100001 mixed_1100001

private theorem check_1100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001) (cross:=mixed_1100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001) (ps:=profiles) box_1100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw44,pw42,pw56] (by decide +kernel) (gx:=gap8Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw168 := cornerPower qLo qHi (18216857/33554432:ℚ) (3797928517664,3797928517692) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (23726183/33554432:ℚ) (5773354821784,5773354821809) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (6948967/33554432:ℚ) (824433555883,824433555900) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (32114791/33554432:ℚ) (9328562369225,9328562369232) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw168,pw169,pw170,pw171]⟩

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw173 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_110001 : Fin 3 → ℚ := ![(-219933/2097152:ℚ), (2990123/4194304:ℚ), (-1087311/4194304:ℚ)]

private def mixed_110001 : ℚ := (574911/1048576:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 1 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt15 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw172,pw156,pw173] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def pw174 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (6297741/16777216:ℚ) (2116132336915,2116132336940) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (16770931/16777216:ℚ) (9994063140271,9994063140274) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (6285/16777216:ℚ) (37090382,37090385) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (10479475/16777216:ℚ) (4743127266203,4743127266230) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw7,pw174,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (12099769/33554432:ℚ) (1985659159485,1985659159510) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (29843271/33554432:ℚ) (8304622785033,8304622785047) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (483143/33554432:ℚ) (12050788227,12050788230) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (25648967/33554432:ℚ) (6532306518111,6532306518132) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw40,pw15,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (14696275/33554432:ℚ) (2702236711511,2702236711537) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (31441069/33554432:ℚ) (9020294307260,9020294307269) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (2080941/33554432:ℚ) (121947649136,121947649143) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (23052461/33554432:ℚ) (5515684921242,5515684921267) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw40,pw174,![pw183,pw184,pw185,pw186]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw41.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw187 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def shift_11001000 : Fin 3 → ℚ := ![(-238121/524288:ℚ), (12920095/16777216:ℚ), (-815635/2097152:ℚ)]

private def mixed_11001000 : ℚ := (316281/262144:ℚ)

private def form_11001000 : CornerBilinear := cornerBilinearOf 1 shift_11001000 mixed_11001000

private theorem check_11001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000) (cross:=mixed_11001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000) (ps:=profiles) box_11001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw29,pw187,pw52] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11001001 : RayRectangle := box_1100100.half true true

private def pw188 := cornerPower qLo qHi (8893433/16777216:ℚ) (3656826539687,3656826539715) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (16272391/16777216:ℚ) (9527300987792,9527300987798) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1592327/16777216:ℚ) (239374809572,239374809581) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (9980935/16777216:ℚ) (4390498348327,4390498348355) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw40,pw3,![pw188,pw189,pw190,pw191]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw62.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw62 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_11001001 : Fin 3 → ℚ := ![(-843257/524288:ℚ), (8411447/8388608:ℚ), (-264571/262144:ℚ)]

private def mixed_11001001 : ℚ := (1123129/262144:ℚ)

private def form_11001001 : CornerBilinear := cornerBilinearOf 1 shift_11001001 mixed_11001001

private theorem check_11001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001001) (cross:=mixed_11001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001001) (ps:=profiles) box_11001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt30 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw29,pw42,pw192] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw193 := cornerPower qLo qHi (18682757/33554432:ℚ) (3953027976321,3953027976349) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (31648891/33554432:ℚ) (9114977293830,9114977293839) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (6483067/33554432:ℚ) (738559184608,738559184624) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (23260283/33554432:ℚ) (5594704529572,5594704529597) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw193,pw194,pw195,pw196]⟩

private def shift_1100101 : Fin 3 → ℚ := ![(-1122615/2097152:ℚ), (13584311/16777216:ℚ), (-2654731/4194304:ℚ)]

private def mixed_1100101 : ℚ := (580969/262144:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 1 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt37 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw29,pw156,pw172] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw197 := cornerPower qLo qHi (10779207/16777216:ℚ) (4959938218139,4959938218165) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (14386617/16777216:ℚ) (7837652053241,7837652053256) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (5998009/16777216:ℚ) (1958740894433,1958740894458) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw197,pw198,pw199,pw198]⟩

private def shift_110011 : Fin 3 → ℚ := ![(-1048557/4194304:ℚ), (6193819/8388608:ℚ), (-1514457/4194304:ℚ)]

private def mixed_110011 : ℚ := (591801/524288:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 1 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt43 pt38 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw44,pw62,pw44] (by decide +kernel) (gx:=gap9Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw200 := cornerPower qLo qHi (23645435/33554432:ℚ) (5742243503122,5742243503146) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (18297605/33554432:ℚ) (3824645440494,3824645440522) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (43463429/33554432:ℚ) (15069842955657,15069842955701) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw200,pw201,pw201,pw202]⟩

private def shift_11010 : Fin 3 → ℚ := ![(337501/1048576:ℚ), (523797/1048576:ℚ), (-197511/4194304:ℚ)]

private def mixed_11010 : ℚ := (130011/1048576:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 1 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt38 pt16 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw122,pw74,pw30] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw203 := cornerPower qLo qHi (6853191/8388608:ℚ) (7258467644596,7258467644615) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (5729721/8388608:ℚ) (5465114615213,5465114615239) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (9924025/8388608:ℚ) (13052659605670,13052659605696) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw203,pw204,pw204,pw205]⟩

private def pw206 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_11011 : Fin 3 → ℚ := ![(1692901/4194304:ℚ), (3452361/8388608:ℚ), (1278519/4194304:ℚ)]

private def mixed_11011 : ℚ := (-106443/524288:ℚ)

private def form_11011 : CornerBilinear := cornerBilinearOf 1 shift_11011 mixed_11011

private theorem check_11011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11011) (cross:=mixed_11011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11011) (ps:=profiles) box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt44 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw73,pw192,pw206] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw207 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (11741917/16777216:ℚ) (5680166960525,5680166960550) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (17618211/16777216:ℚ) (10806066412439,10806066412448) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (840995/16777216:ℚ) (87029256252,87029256258) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (5035299/16777216:ℚ) (1484392015720,1484392015742) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw7,pw207,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (6092767/8388608:ℚ) (6024039479780,6024039479804) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (8587297/8388608:ℚ) (10377999690865,10377999690871) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (1247265/8388608:ℚ) (487615097024,487615097037) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (3344417/8388608:ℚ) (2328168202855,2328168202881) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw40,pw207,![pw212,pw213,pw214,pw215]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110000 : Fin 3 → ℚ := ![(234657/524288:ℚ), (6658639/8388608:ℚ), (-310041/524288:ℚ)]

private def mixed_1110000 : ℚ := (45215/262144:ℚ)

private def form_1110000 : CornerBilinear := cornerBilinearOf 1 shift_1110000 mixed_1110000

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000) (cross:=mixed_1110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000) (ps:=profiles) box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt47 pt42 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw20,pw55,pw145] (by decide +kernel) (gx:=gap11Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw216 := cornerPower qLo qHi (25372925/33554432:ℚ) (6421230688094,6421230688116) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (33347331/33554432:ℚ) (9902351423238,9902351423241) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (8181507/33554432:ℚ) (1067948220025,1067948220044) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (16570115/33554432:ℚ) (3268352316163,3268352316191) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw15,pw207,![pw216,pw217,pw218,pw219]⟩

private def shift_1110001 : Fin 3 → ℚ := ![(1413193/2097152:ℚ), (12842713/16777216:ℚ), (-570983/1048576:ℚ)]

private def mixed_1110001 : ℚ := (-52983/262144:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 1 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt48 pt43 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw99,pw41,pw122] (by decide +kernel) (gx:=gap13Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def pw220 := cornerPower qLo qHi (30802267/33554432:ℚ) (8731550398316,8731550398327) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (36306597/33554432:ℚ) (11330843109369,11330843109381) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (11140773/33554432:ℚ) (1742068261109,1742068261132) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw220,pw221,pw222,pw222]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw43.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw223 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw224 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw225 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_111001 : Fin 3 → ℚ := ![(4018771/4194304:ℚ), (3933925/8388608:ℚ), (-165963/1048576:ℚ)]

private def mixed_111001 : ℚ := (-285593/524288:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 1 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt34 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw223,pw224,pw225,pw16] (by decide +kernel) (gx:=gap8Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw226 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1364085/2097152:ℚ) (5057632514670,5057632514696) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (2043787/2097152:ℚ) (9599696249253,9599696249259) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (470923/2097152:ℚ) (937273879561,937273879579) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (1257355/2097152:ℚ) (4444938105811,4444938105838) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw15,pw226,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (23651443/33554432:ℚ) (5744556182805,5744556182829) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (30874509/33554432:ℚ) (8764030333256,8764030333266) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (14097293/33554432:ℚ) (2529767860170,2529767860197) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (26680205/33554432:ℚ) (6953444255776,6953444255796) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw226,![pw231,pw232,pw233,pw234]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110100 : Fin 3 → ℚ := ![(-2879649/4194304:ℚ), (2217353/2097152:ℚ), (-2095025/2097152:ℚ)]

private def mixed_1110100 : ℚ := (524787/262144:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 1 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt51 pt44 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw122,pw29,pw72,pw73] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw235 := cornerPower qLo qHi (6508043/8388608:ℚ) (6687665578416,6687665578437) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (8172021/8388608:ℚ) (9593877091258,9593877091264) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (3977717/8388608:ℚ) (3064667494417,3064667494445) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (6074869/8388608:ℚ) (5996015921304,5996015921327) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw3,pw207,![pw235,pw236,pw237,pw238]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw145.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110101 : Fin 3 → ℚ := ![(-3465959/4194304:ℚ), (2543743/2097152:ℚ), (-2617249/2097152:ℚ)]

private def mixed_1110101 : ℚ := (291709/131072:ℚ)

private def form_1110101 : CornerBilinear := cornerBilinearOf 1 shift_1110101 mixed_1110101

private theorem check_1110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110101) (cross:=mixed_1110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110101) (ps:=profiles) box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt49 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw29,pw16,pw147] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw239 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (28266689/33554432:ℚ) (7620088153516,7620088153533) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (34647871/33554432:ℚ) (10521392865000,10521392865006) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (9482047/33554432:ℚ) (1349263703354,1349263703375) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (13676351/33554432:ℚ) (2411092466071,2411092466097) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw15,pw239,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower qLo qHi (29471793/33554432:ℚ) (8141378189285,8141378189299) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (33442767/33554432:ℚ) (9947305771241,9947305771244) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (16665551/33554432:ℚ) (3298238121209,3298238121237) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (20859855/33554432:ℚ) (4707632476403,4707632476430) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw3,pw239,![pw244,pw245,pw246,pw247]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw43.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110110 : Fin 3 → ℚ := ![(6810199/4194304:ℚ), (1537745/4194304:ℚ), (-250755/2097152:ℚ)]

private def mixed_1110110 : ℚ := (-545857/524288:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 1 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt54 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw20,pw16,pw43] (by decide +kernel) (gx:=gap9Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw248 := cornerPower qLo qHi (32770747/33554432:ℚ) (9632358931238,9632358931244) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (34338117/33554432:ℚ) (10372698638718,10372698638723) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (17560901/33554432:ℚ) (3583468870393,3583468870421) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw248,pw249,pw250,pw250]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw73.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110111 : Fin 3 → ℚ := ![(260401/131072:ℚ), (2121045/16777216:ℚ), (162475/1048576:ℚ)]

private def mixed_1110111 : ℚ := (-47711/32768:ℚ)

private def form_1110111 : CornerBilinear := cornerBilinearOf 1 shift_1110111 mixed_1110111

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110111) (cross:=mixed_1110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110111) (ps:=profiles) box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt50 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw173,pw31,pw145] (by decide +kernel) (gx:=gap9Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw251 := cornerPower qLo qHi (24837399/33554432:ℚ) (6207754189490,6207754189513) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (25494249/33554432:ℚ) (6469963335054,6469963335076) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (17105641/33554432:ℚ) (3437346152228,3437346152256) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (33882857/33554432:ℚ) (10155576908942,10155576908946) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw207,pw3,![pw251,pw252,pw253,pw254]⟩

private def pw255 := cornerPower qLo qHi (28250439/33554432:ℚ) (7613146157237,7613146157254) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (30469817/33554432:ℚ) (8582655842306,8582655842318) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (22081209/33554432:ℚ) (5151924039837,5151924039863) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw207,pw207,![pw255,pw256,pw257,pw256]⟩

private def shift_111100 : Fin 3 → ℚ := ![(-1206117/4194304:ℚ), (1870895/2097152:ℚ), (-1200445/2097152:ℚ)]

private def mixed_111100 : ℚ := (530359/524288:ℚ)

private def form_111100 : CornerBilinear := cornerBilinearOf 1 shift_111100 mixed_111100

private theorem check_111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100) (cross:=mixed_111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100) (ps:=profiles) box_111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt53 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw29,pw192,pw99] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_111101 : RayRectangle := box_11110.half false true

private def pw258 := cornerPower qLo qHi (971699/1048576:ℚ) (8863152266058,8863152266068) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (863309/1048576:ℚ) (7348113217384,7348113217402) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (1125453/1048576:ℚ) (11186696504179,11186696504191) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw207,![pw258,pw259,pw259,pw260]⟩

private def pw261 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_111101 : Fin 3 → ℚ := ![(2156067/4194304:ℚ), (152519/524288:ℚ), (396739/1048576:ℚ)]

private def mixed_111101 : ℚ := (-67141/262144:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 1 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt58 pt46 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw223,pw223,pw172,pw261] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw262 := cornerPower qLo qHi (27013213/33554432:ℚ) (7091503122403,7091503122422) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (31707043/33554432:ℚ) (9141536434140,9141536434148) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (19124131/33554432:ℚ) (4102065476327,4102065476355) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (27512739/33554432:ℚ) (7300469192713,7300469192732) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw226,pw207,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (30178025/33554432:ℚ) (8452751260387,8452751260399) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (32736535/33554432:ℚ) (9616425433529,9616425433534) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (20153623/33554432:ℚ) (4457531649852,4457531649879) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (24347927/33554432:ℚ) (6014976026145,6014976026169) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw226,pw239,![pw266,pw267,pw268,pw269]⟩

private def shift_11111000 : Fin 3 → ℚ := ![(-532743/2097152:ℚ), (10951175/8388608:ℚ), (-2441705/2097152:ℚ)]

private def mixed_11111000 : ℚ := (274809/262144:ℚ)

private def form_11111000 : CornerBilinear := cornerBilinearOf 1 shift_11111000 mixed_11111000

private theorem check_11111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111000) (cross:=mixed_11111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111000) (ps:=profiles) box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt55 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw29,pw145,pw172] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw270 := cornerPower qLo qHi (30300847/33554432:ℚ) (8507341978436,8507341978449) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (32613713/33554432:ℚ) (9559304008063,9559304008069) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (24225105/33554432:ℚ) (5966955669320,5966955669344) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (28419409/33554432:ℚ) (7685444112574,7685444112591) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw207,pw239,![pw270,pw271,pw272,pw273]⟩

private def shift_11111001 : Fin 3 → ℚ := ![(-2913249/1048576:ℚ), (48371125/16777216:ℚ), (-103745/32768:ℚ)]

private def mixed_11111001 : ℚ := (278601/65536:ℚ)

private def form_11111001 : CornerBilinear := cornerBilinearOf 1 shift_11111001 mixed_11111001

private theorem check_11111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111001) (cross:=mixed_11111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111001) (ps:=profiles) box_11111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt58 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw29,pw43,pw223] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_1111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw274 := cornerPower qLo qHi (33177253/33554432:ℚ) (9822424038738,9822424038742) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (33931611/33554432:ℚ) (10178747468371,10178747468375) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (25543003/33554432:ℚ) (6489584808706,6489584808728) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw207,pw0,![pw274,pw275,pw276,pw276]⟩

private def shift_1111101 : Fin 3 → ℚ := ![(203707/2097152:ℚ), (17971881/16777216:ℚ), (-1023449/1048576:ℚ)]

private def mixed_1111101 : ℚ := (105637/131072:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 1 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw99,pw52,pw73] (by decide +kernel) (gx:=gap16Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw277 := cornerPower qLo qHi (32906697/33554432:ℚ) (9695770844320,9695770844325) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (30007863/33554432:ℚ) (8377333876477,8377333876490) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (34202167/33554432:ℚ) (10307684170260,10307684170265) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw239,![pw277,pw278,pw278,pw279]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(-78099/4194304:ℚ), (6823217/8388608:ℚ), (-667493/2097152:ℚ)]

private def mixed_1111110 : ℚ := (238079/524288:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 1 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt62 pt59 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw29,pw56,pw173] (by decide +kernel) (gx:=gap17Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def pw280 := cornerPower qLo qHi (7873963/8388608:ℚ) (9045217829759,9045217829768) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (7854677/8388608:ℚ) (9010128467506,9010128467515) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (6806101/8388608:ℚ) (7179577042109,7179577042128) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw239,pw239,![pw280,pw281,pw282,pw281]⟩

private def pw283 := cornerPower qLo qHi (2122137/2097152:ℚ) (10189485793237,10189485793242) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (2072167/2097152:ℚ) (9811830185654,9811830185658) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (1810023/2097152:ℚ) (7918597718221,7918597718237) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw239,pw0,![pw283,pw284,pw285,pw285]⟩

private def shift_11111110 : Fin 3 → ℚ := ![(-2024315/2097152:ℚ), (31340013/16777216:ℚ), (-1643825/1048576:ℚ)]

private def mixed_11111110 : ℚ := (209033/131072:ℚ)

private def form_11111110 : CornerBilinear := cornerBilinearOf 1 shift_11111110 mixed_11111110

private theorem check_11111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111110) (cross:=mixed_11111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111110) (ps:=profiles) box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw99,pw73,pw223] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11111111 : RayRectangle := box_1111111.half false true

private def pw286 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw286,pw287,pw287,pw287]⟩

private def shift_11111111 : Fin 3 → ℚ := ![(-989837/524288:ℚ), (11221311/4194304:ℚ), (-5006843/2097152:ℚ)]

private def mixed_11111111 : ℚ := (663665/262144:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 1 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt64 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw29,pw44,pw99] (by decide +kernel) (gx:=gap21Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(19/40:ℚ), (87/400:ℚ), (87/400:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (99/400:ℚ), (99/400:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (39/400:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (63/400:ℚ), (3/100:ℚ)], ![(193/400:ℚ), (27/80:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (69/800:ℚ), (69/800:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (57/400:ℚ), (3/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(298887871/1000000000:ℚ), (60134169/200000000:ℚ), (100110321/250000000:ℚ)], ![(273572201/1000000000:ℚ), (270607699/1000000000:ℚ), (4558201/10000000:ℚ)], ![(179692549/1000000000:ℚ), (26306309/62500000:ℚ), (399406507/1000000000:ℚ)], ![(182946937/1000000000:ℚ), (361546189/1000000000:ℚ), (227753437/500000000:ℚ)], ![(175301353/1000000000:ℚ), (210945103/500000000:ℚ), (402808441/1000000000:ℚ)], ![(294235591/1000000000:ℚ), (293917211/1000000000:ℚ), (205923599/500000000:ℚ)], ![(13254459/50000000:ℚ), (265114047/1000000000:ℚ), (469796773/1000000000:ℚ)], ![(44175909/250000000:ℚ), (82378231/200000000:ℚ), (411405209/1000000000:ℚ)], ![(84668467/500000000:ℚ), (10384459/25000000:ℚ), (207642353/500000000:ℚ)], ![(21157651/125000000:ℚ), (360768399/1000000000:ℚ), (469970393/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaSeamLowStrip110Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamLowStrip010Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(11/25:ℚ), (47/200:ℚ), (47/200:ℚ), (9/100:ℚ)],![(15177963/50000000:ℚ), (306550479/1000000000:ℚ), (389890261/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)],![(288091999/1000000000:ℚ), (283049199/1000000000:ℚ), (214429401/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (137/400:ℚ), (51/400:ℚ), (9/100:ℚ)],![(104759259/500000000:ℚ), (396936447/1000000000:ℚ), (78709007/200000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (137/400:ℚ), (3/16:ℚ), (3/100:ℚ)],![(212044029/1000000000:ℚ), (357698021/1000000000:ℚ), (8605159/20000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (9/40:ℚ), (9/40:ℚ), (9/100:ℚ)],![(300509239/1000000000:ℚ), (297789363/1000000000:ℚ), (200850699/500000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (51/200:ℚ), (51/200:ℚ), (3/100:ℚ)],![(69471091/250000000:ℚ), (274673237/1000000000:ℚ), (447442399/1000000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (43/400:ℚ), (9/100:ℚ)],![(48225867/250000000:ℚ), (398036843/1000000000:ℚ), (409059689/1000000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (137/400:ℚ), (67/400:ℚ), (3/100:ℚ)],![(48225867/250000000:ℚ), (44731649/125000000:ℚ), (22462167/50000000:ℚ)]⟩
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

private def pw1 := cornerPower qLo qHi (4993333/16777216:ℚ) (1464831570396,1464831570418) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (28561099/16777216:ℚ) (23238791539981,23238791540116) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1740529/16777216:ℚ) (275635828526,275635828536) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (10129137/16777216:ℚ) (4494273607695,4494273607722) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (23425295/16777216:ℚ) (16973224784935,16973224784998) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (2090429/33554432:ℚ) (122830090265,122830090271) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (31464003/33554432:ℚ) (9030725040496,9030725040505) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (35644861/33554432:ℚ) (11005266518057,11005266518067) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1494613/33554432:ℚ) (72171406477,72171406482) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15282603/33554432:ℚ) (2875093681257,2875093681284) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (18271829/33554432:ℚ) (3816109479204,3816109479231) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (32059819/33554432:ℚ) (9303266324923,9303266324930) (by decide +kernel)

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

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(14722111/16777216:ℚ), (11697561/16777216:ℚ), (2401783/4194304:ℚ)]

private def mixed_000 : ℚ := (1460283/4194304:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 1 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw21 := cornerPower qLo qHi (191101/33554432:ℚ) (2770590746,2770590749) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (33363331/33554432:ℚ) (9909882848416,9909882848420) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (33745533/33554432:ℚ) (10090417879565,10090417879568) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw21,pw22,pw23,pw21]⟩

private def pw24 := cornerPower qLo qHi (1012501/33554432:ℚ) (38930971318,38930971322) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (17789717/33554432:ℚ) (3657755594837,3657755594865) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (32541931/33554432:ℚ) (9525978189578,9525978189584) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw26,pw25]⟩

private def pw27 := cornerPower qLo qHi (2027187/33554432:ℚ) (116992715339,116992715345) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (31527245/33554432:ℚ) (9059511509688,9059511509697) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (18804403/33554432:ℚ) (3993900483897,3993900483925) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (14750029/33554432:ℚ) (2717919021079,2717919021106) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(3276261/4194304:ℚ), (12913943/16777216:ℚ), (5981391/8388608:ℚ)]

private def mixed_0010 : ℚ := (632471/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 1 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw35 := cornerPower qLo qHi (9193/2097152:ℚ) (1829720614,1829720617) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1563671/2097152:ℚ) (6279742053098,6279742053120) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (1582057/2097152:ℚ) (6397175352300,6397175352322) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (1039383/2097152:ℚ) (3287133685168,3287133685196) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (3912425/33554432:ℚ) (331702213925,331702213936) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (21253399/33554432:ℚ) (4849175090761,4849175090788) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (12301033/33554432:ℚ) (2038262781123,2038262781148) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (29642007/33554432:ℚ) (8216029606556,8216029606570) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw44.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw45 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(420631/1048576:ℚ), (10446979/16777216:ℚ), (444123/1048576:ℚ)]

private def mixed_00110 : ℚ := (-1258223/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw45,pw32,pw46] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw47 := cornerPower qLo qHi (549245/16777216:ℚ) (44300021523,44300021528) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (12033667/16777216:ℚ) (5905479823594,5905479823618) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (8937853/16777216:ℚ) (3685817727521,3685817727549) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw47,pw48,pw49,pw48]⟩

private def pw50 := cornerPower qLo qHi (3814105/33554432:ℚ) (318587826061,318587826072) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (29740327/33554432:ℚ) (8259264677776,8259264677790) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (12202713/33554432:ℚ) (2012501831844,2012501831869) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (21351719/33554432:ℚ) (4884778138643,4884778138669) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw50,pw51,pw52,pw53]⟩

private def gap4Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(1203693/2097152:ℚ), (11176193/16777216:ℚ), (643173/4194304:ℚ)]

private def mixed_001110 : ℚ := (-208879/262144:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 1 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw46,pw54,pw55] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half false true

private def pw56 := cornerPower qLo qHi (2883583/16777216:ℚ) (613536758466,613536758480) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (13893633/16777216:ℚ) (7416262877360,7416262877378) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw56,pw57,pw56,pw57]⟩

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_001111 : Fin 3 → ℚ := ![(2241243/4194304:ℚ), (5505025/8388608:ℚ), (2339563/4194304:ℚ)]

private def mixed_001111 : ℚ := (430437/524288:ℚ)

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

private def pw61 := cornerPower qLo qHi (630659/16777216:ℚ) (55150167547,55150167552) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32923773/16777216:ℚ) (29111239648368,29111239648580) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw61,pw61,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (12385485/33554432:ℚ) (2060486559165,2060486559190) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (4391731/33554432:ℚ) (398379673848,398379673860) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (54723379/33554432:ℚ) (21711134206694,21711134206810) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw63,pw64,pw64,pw65]⟩

private def gap5Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(-1652781/16777216:ℚ), (11697561/16777216:ℚ), (2401783/4194304:ℚ)]

private def mixed_010 : ℚ := (-7539125/8388608:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 1 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw67,pw46,pw68] (by decide +kernel) (gx:=gap5Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw69 := cornerPower qLo qHi (2564473/16777216:ℚ) (509461759890,509461759904) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (5824135/16777216:ℚ) (1869510965857,1869510965881) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (22601351/16777216:ℚ) (16036778690303,16036778690357) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw69,pw70,pw69,pw71]⟩

private def pw72 := cornerPower qLo qHi (3789787/8388608:ℚ) (2838369352404,2838369352431) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (4598821/8388608:ℚ) (3857056572081,3857056572109) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (404517/8388608:ℚ) (81845664314,81845664320) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (8793125/8388608:ℚ) (10775012621421,10775012621430) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw72,pw73,pw74,pw75]⟩

private def gap6Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_0110 : Fin 3 → ℚ := ![(-501687/4194304:ℚ), (5505025/8388608:ℚ), (4116055/8388608:ℚ)]

private def mixed_0110 : ℚ := (-5757649/4194304:ℚ)

private def form_0110 : CornerBilinear := cornerBilinearOf 1 shift_0110 mixed_0110

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110) (cross:=mixed_0110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110) (ps:=profiles) box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw76,pw60,pw77] (by decide +kernel) (gx:=gap6Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0111 : RayRectangle := box_011.half false true

private def pw78 := cornerPower qLo qHi (10758689/16777216:ℚ) (4944982696860,4944982696886) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (6018527/16777216:ℚ) (1969371499706,1969371499731) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (22795743/16777216:ℚ) (16255943066224,16255943066280) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw78,pw79,pw79,pw80]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(1015189/4194304:ℚ), (3988149/8388608:ℚ), (-2539903/8388608:ℚ)]

private def mixed_0111 : ℚ := (898309/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 1 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt13 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw60,pw66,pw82] (by decide +kernel) (gx:=gap7Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def pw83 := cornerPower qLo qHi (6661465/33554432:ℚ) (771029167569,771029167586) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (35281575/33554432:ℚ) (10828021953468,10828021953477) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (31827289/33554432:ℚ) (9196545502101,9196545502110) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw83,pw84,pw85,pw83]⟩

private def pw86 := cornerPower qLo qHi (8750883/33554432:ℚ) (1188120626691,1188120626711) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (33192157/33554432:ℚ) (9829418546269,9829418546273) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (17139491/33554432:ℚ) (3448133453359,3448133453387) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (8026333/33554432:ℚ) (1036023098667,1036023098686) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw86,pw87,pw88,pw89]⟩

private def gap8Cap : ℚ := 4*(pw43.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw43 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(3276261/4194304:ℚ), (12913943/16777216:ℚ), (-695681/1048576:ℚ)]

private def mixed_10000 : ℚ := (-63333/524288:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 1 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt17 pt6 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw20,pw91,pw67] (by decide +kernel) (gx:=gap1Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw92 := cornerPower qLo qHi (9706713/33554432:ℚ) (1400283725467,1400283725489) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (40624935/33554432:ℚ) (13540032418437,13540032418467) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (26483929/33554432:ℚ) (6872542008819,6872542008840) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw92,pw93,pw94,pw92]⟩

private def pw95 := cornerPower qLo qHi (3385735/8388608:ℚ) (2373920826936,2373920826961) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (9197177/8388608:ℚ) (11570242531480,11570242531494) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (808569/8388608:ℚ) (245313353152,245313353161) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw95,pw96,pw95,pw97]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw44.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(8045999/8388608:ℚ), (12475781/16777216:ℚ), (-1172281/2097152:ℚ)]

private def mixed_10001 : ℚ := (-1746809/2097152:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 1 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw99,pw46,pw17] (by decide +kernel) (gx:=gap1Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw100 := cornerPower qLo qHi (571693/4194304:ℚ) (424834387718,424834387730) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (4146899/4194304:ℚ) (9821456947727,9821456947731) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (2144557/4194304:ℚ) (3453544542590,3453544542617) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1525459/4194304:ℚ) (2012752516336,2012752516361) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (5497281/33554432:ℚ) (568656963239,568656963253) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (32251455/33554432:ℚ) (9391559769804,9391559769811) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (9691585/33554432:ℚ) (1396826351915,1396826351937) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (19668543/33554432:ℚ) (4288683937686,4288683937713) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap10Cap : ℚ := 4*(pw108.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw108 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001000 : Fin 3 → ℚ := ![(1203693/2097152:ℚ), (11176193/16777216:ℚ), (1277157/2097152:ℚ)]

private def mixed_1001000 : ℚ := (863181/524288:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 1 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt21 pt10 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw58,pw32,pw60,pw81] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw109 := cornerPower qLo qHi (277089/1048576:ℚ) (1213172000802,1213172000822) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1033631/1048576:ℚ) (9775044200089,9775044200094) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (509343/1048576:ℚ) (3183994352943,3183994352971) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw109,pw110,pw109,pw111]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw31.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw112 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_1001001 : Fin 3 → ℚ := ![(2462795/4194304:ℚ), (12917993/16777216:ℚ), (-464643/2097152:ℚ)]

private def mixed_1001001 : ℚ := (201943/131072:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 1 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt18 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw32,pw34,pw112] (by decide +kernel) (gx:=gap3Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw113 := cornerPower qLo qHi (71215/524288:ℚ) (422512912467,422512912479) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (453073/524288:ℚ) (7934336707895,7934336707911) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (136751/524288:ℚ) (1188374779369,1188374779389) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (387537/524288:ℚ) (6193882776656,6193882776679) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw43,pw7,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (6697945/33554432:ℚ) (777732170498,777732170515) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (31050791/33554432:ℚ) (8843473189750,8843473189760) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (22662183/33554432:ℚ) (5368414922549,5368414922574) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw117,pw118,pw117,pw119]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw31.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw120 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(1353497/2097152:ℚ), (11475801/16777216:ℚ), (-250021/1048576:ℚ)]

private def mixed_10010100 : ℚ := (-457009/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 1 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt22 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw46,pw66,pw45] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def pw121 := cornerPower qLo qHi (1943641/8388608:ℚ) (984989871635,984989871653) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (7493543/8388608:ℚ) (8362431312668,8362431312681) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (895065/8388608:ℚ) (288189034974,288189034984) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (6444967/8388608:ℚ) (6585224827592,6585224827613) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw7,pw43,![pw121,pw122,pw123,pw124]⟩

private def gap13Cap : ℚ := 4*(pw108.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw108 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw125 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_10010101 : Fin 3 → ℚ := ![(443873/1048576:ℚ), (5505025/8388608:ℚ), (44877/1048576:ℚ)]

private def mixed_10010101 : ℚ := (132787/262144:ℚ)

private def form_10010101 : CornerBilinear := cornerBilinearOf 1 shift_10010101 mixed_10010101

private theorem check_10010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101) (cross:=mixed_10010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101) (ps:=profiles) box_10010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt11 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw125,pw90,pw76] (by decide +kernel) (gx:=gap13Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw126 := cornerPower qLo qHi (4471499/16777216:ℚ) (1229727041487,1229727041507) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (16500021/16777216:ℚ) (9739399128358,9739399128363) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (2374347/16777216:ℚ) (450908423634,450908423647) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (10208565/16777216:ℚ) (4550258844789,4550258844816) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_10010110 : Fin 3 → ℚ := ![(-114013/1048576:ℚ), (4999573/8388608:ℚ), (976613/2097152:ℚ)]

private def mixed_10010110 : ℚ := (562257/131072:ℚ)

private def form_10010110 : CornerBilinear := cornerBilinearOf 1 shift_10010110 mixed_10010110

private theorem check_10010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110) (cross:=mixed_10010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110) (ps:=profiles) box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw32,pw17,pw130] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw131 := cornerPower qLo qHi (1754499/8388608:ℚ) (837451555093,837451555110) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (7682685/8388608:ℚ) (8699435797647,8699435797658) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1230211/8388608:ℚ) (477090146550,477090146563) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (6109821/8388608:ℚ) (6050786398082,6050786398105) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw108,pw43,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (2422777/8388608:ℚ) (1396717388996,1396717389018) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (8062983/8388608:ℚ) (9391779924353,9391779924360) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (849913/8388608:ℚ) (265489489547,265489489557) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (5441543/8388608:ℚ) (5035910816609,5035910816635) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw108,pw15,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw140 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw140.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110 : Fin 3 → ℚ := ![(144573/131072:ℚ), (3135085/4194304:ℚ), (-1004019/2097152:ℚ)]

private def mixed_100101110 : ℚ := (-428059/131072:ℚ)

private def form_100101110 : CornerBilinear := cornerBilinearOf 1 shift_100101110 mixed_100101110

private theorem check_100101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110) (cross:=mixed_100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110) (ps:=profiles) box_100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw32,pw120,pw45] (by decide +kernel) (gx:=gap14Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw141 := cornerPower qLo qHi (1262435/4194304:ℚ) (1491145122297,1491145122319) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (3980445/4194304:ℚ) (9203998366872,9203998366880) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (213859/4194304:ℚ) (89409704190,89409704196) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2931869/4194304:ℚ) (5669098631047,5669098631071) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw141,pw142,pw143,pw144]⟩

private def gap15Cap : ℚ := 4*(pw139.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw139 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_100101111 : Fin 3 → ℚ := ![(-14047/262144:ℚ), (707973/1048576:ℚ), (-56941/524288:ℚ)]

private def mixed_100101111 : ℚ := (87049/32768:ℚ)

private def form_100101111 : CornerBilinear := cornerBilinearOf 1 shift_100101111 mixed_100101111

private theorem check_100101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101111) (cross:=mixed_100101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101111) (ps:=profiles) box_100101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw46,pw145,pw54] (by decide +kernel) (gx:=gap15Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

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

private def pw146 := cornerPower qLo qHi (15876899/33554432:ℚ) (3054303673752,3054303673779) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (34454749/33554432:ℚ) (10428594934130,10428594934135) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (7488291/33554432:ℚ) (928127087449,928127087467) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (9288925/33554432:ℚ) (1305968153465,1305968153486) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(6296333/4194304:ℚ), (1063903/1048576:ℚ), (-5033741/4194304:ℚ)]

private def mixed_100110 : ℚ := (-1108997/524288:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt23 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw150,pw34,pw16] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw151 := cornerPower qLo qHi (16904945/33554432:ℚ) (3373645145429,3373645145456) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (33426703/33554432:ℚ) (9939733695857,9939733695861) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (4322033/33554432:ℚ) (388405528498,388405528510) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (12455183/33554432:ℚ) (2078894692108,2078894692133) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw151,pw152,pw153,pw154]⟩

private def shift_1001110 : Fin 3 → ℚ := ![(1486449/1048576:ℚ), (16671911/16777216:ℚ), (-4719539/4194304:ℚ)]

private def mixed_1001110 : ℚ := (-118987/65536:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 1 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt31 pt27 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw91,pw90,pw18] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half false false

private def pw155 := cornerPower qLo qHi (17413467/33554432:ℚ) (3535902009409,3535902009436) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (32918181/33554432:ℚ) (9701134421700,9701134421705) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (2733403/33554432:ℚ) (187889526534,187889526542) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (14043813/33554432:ℚ) (2514573831748,2514573831774) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw108,pw3,![pw155,pw156,pw157,pw158]⟩

private def shift_10011110 : Fin 3 → ℚ := ![(30439/524288:ℚ), (13820769/16777216:ℚ), (-3288467/4194304:ℚ)]

private def mixed_10011110 : ℚ := (59897/65536:ℚ)

private def form_10011110 : CornerBilinear := cornerBilinearOf 1 shift_10011110 mixed_10011110

private theorem check_10011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011110) (cross:=mixed_10011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011110) (ps:=profiles) box_10011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt32 pt29 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw32,pw145,pw81] (by decide +kernel) (gx:=gap14Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10011111 : RayRectangle := box_1001111.half false true

private def box_100111110 : RayRectangle := box_10011111.half true false

private def pw159 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (13215637/33554432:ℚ) (2283632613402,2283632613428) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (32921707/33554432:ℚ) (9702781452037,9702781452042) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (2729877/33554432:ℚ) (187505522055,187505522063) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (18241643/33554432:ℚ) (3806122056863,3806122056891) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw108,pw159,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (6674511/16777216:ℚ) (2320271518934,2320271518960) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (16394161/16777216:ℚ) (9640547891312,9640547891318) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (383055/16777216:ℚ) (25023578623,25023578627) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (10102705/16777216:ℚ) (4475699653626,4475699653653) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw7,pw159,![pw164,pw165,pw166,pw167]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw44.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100111110 : Fin 3 → ℚ := ![(45115/524288:ℚ), (3294205/4194304:ℚ), (-576195/1048576:ℚ)]

private def mixed_100111110 : ℚ := (274987/131072:ℚ)

private def form_100111110 : CornerBilinear := cornerBilinearOf 1 shift_100111110 mixed_100111110

private theorem check_100111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111110) (cross:=mixed_100111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111110) (ps:=profiles) box_100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt34 pt30 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw32,pw31,pw55] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_100111111 : RayRectangle := box_10011111.half true true

private def pw168 := cornerPower qLo qHi (17551105/33554432:ℚ) (3580301099667,3580301099695) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (32780543/33554432:ℚ) (9636922998660,9636922998666) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (773889/33554432:ℚ) (25427490958,25427490962) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (16003327/33554432:ℚ) (3092941972245,3092941972273) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw168,pw169,pw170,pw171]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw66.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_100111111 : Fin 3 → ℚ := ![(463975/524288:ℚ), (16034443/16777216:ℚ), (-2104931/2097152:ℚ)]

private def mixed_100111111 : ℚ := (-4253/131072:ℚ)

private def form_100111111 : CornerBilinear := cornerBilinearOf 1 shift_100111111 mixed_100111111

private theorem check_100111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100111111) (cross:=mixed_100111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100111111) (ps:=profiles) box_100111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt33 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw32,pw172,pw18] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_10011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011111 :=
  adaptiveCornerCheck_split box_10011111 true check_100111110 check_100111111

private theorem check_1001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_split box_1001111 false check_10011110 check_10011111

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

private def pw173 := cornerPower qLo qHi (16573139/33554432:ℚ) (3269297741641,3269297741669) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (50535725/33554432:ℚ) (19137419463652,19137419463738) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw173,pw174,pw173,pw173]⟩

private def pw175 := cornerPower qLo qHi (10785815/16777216:ℚ) (4964758321334,4964758321360) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (22768617/16777216:ℚ) (16225294372935,16225294372990) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (2397207/16777216:ℚ) (457808581155,457808581168) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw175,pw176,pw177,pw177]⟩

private def pw178 := cornerPower (2-qHi) (2-qLo) (32/49:ℚ) (8379130004937,8379130004978) (by decide +kernel)

private def pw179 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_1010 : Fin 3 → ℚ := ![(5714645/8388608:ℚ), (8589003/16777216:ℚ), (-401173/4194304:ℚ)]

private def mixed_1010 : ℚ := (-145283/524288:ℚ)

private def form_1010 : CornerBilinear := cornerBilinearOf 1 shift_1010 mixed_1010

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010) (cross:=mixed_1010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010) (ps:=profiles) box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt37 pt20 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw178,pw179,pw16] (by decide +kernel) (gx:=gap1Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw180 := cornerPower qLo qHi (12737927/16777216:ℚ) (6462565805487,6462565805509) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (20816505/16777216:ℚ) (14076407757045,14076407757081) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (155015/16777216:ℚ) (5965373009,5965373013) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw180,pw181,pw182,pw182]⟩

private def shift_10110 : Fin 3 → ℚ := ![(1715305/2097152:ℚ), (4867789/8388608:ℚ), (-695153/2097152:ℚ)]

private def mixed_10110 : ℚ := (-1570265/2097152:ℚ)

private def form_10110 : CornerBilinear := cornerBilinearOf 1 shift_10110 mixed_10110

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110) (cross:=mixed_10110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110) (ps:=profiles) box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt38 pt31 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw77,pw98,pw90] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw183 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (10197541/16777216:ℚ) (4542473239383,4542473239410) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (19162587/16777216:ℚ) (12345441083774,12345441083794) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (1808933/16777216:ℚ) (293001518555,293001518564) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (2385371/16777216:ℚ) (454231125232,454231125245) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw15,pw183,![pw184,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (22179577/33554432:ℚ) (5188347783872,5188347783898) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (36540679/33554432:ℚ) (11446849297879,11446849297892) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1208057/33554432:ℚ) (51504968819,51504968824) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (7180551/33554432:ℚ) (868403566230,868403566247) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw43,pw183,![pw188,pw189,pw190,pw191]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_1011100 : Fin 3 → ℚ := ![(645501/524288:ℚ), (10906387/16777216:ℚ), (-1836777/4194304:ℚ)]

private def mixed_1011100 : ℚ := (-756449/524288:ℚ)

private def form_1011100 : CornerBilinear := cornerBilinearOf 1 shift_1011100 mixed_1011100

private theorem check_1011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011100) (cross:=mixed_1011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011100) (ps:=profiles) box_1011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt40 pt32 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw130,pw192,pw44,pw66] (by decide +kernel) (gx:=gap12Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1011101 : RayRectangle := box_101110.half false true

private def pw193 := cornerPower qLo qHi (24590629/33554432:ℚ) (6110283477094,6110283477118) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (34129627/33554432:ℚ) (10273055608467,10273055608472) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (575195/33554432:ℚ) (15887646933,15887646936) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (8963803/33554432:ℚ) (1234264447186,1234264447207) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw7,pw183,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_1011101 : Fin 3 → ℚ := ![(622597/262144:ℚ), (13305159/16777216:ℚ), (-711305/1048576:ℚ)]

private def mixed_1011101 : ℚ := (-441223/131072:ℚ)

private def form_1011101 : CornerBilinear := cornerBilinearOf 1 shift_1011101 mixed_1011101

private theorem check_1011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011101) (cross:=mixed_1011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011101) (ps:=profiles) box_1011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt41 pt36 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw197,pw145,pw16] (by decide +kernel) (gx:=gap13Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def pw198 := cornerPower qLo qHi (15204703/16777216:ℚ) (8555701118633,8555701118645) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (18349729/16777216:ℚ) (11525784854075,11525784854089) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1572513/16777216:ℚ) (234670985075,234670985084) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw198,pw199,pw200,pw200]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw45.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw201 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_101111 : Fin 3 → ℚ := ![(553193/1048576:ℚ), (4821459/8388608:ℚ), (-1624473/4194304:ℚ)]

private def mixed_101111 : ℚ := (-738005/1048576:ℚ)

private def form_101111 : CornerBilinear := cornerBilinearOf 1 shift_101111 mixed_101111

private theorem check_101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111) (cross:=mixed_101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111) (ps:=profiles) box_101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt39 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw201,pw31,pw90] (by decide +kernel) (gx:=gap4Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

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

private def pw202 := cornerPower qLo qHi (5086711/16777216:ℚ) (1508485523189,1508485523211) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (11690505/16777216:ℚ) (5640798473837,5640798473861) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (892407/16777216:ℚ) (95611261760,95611261766) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (15884809/16777216:ℚ) (9170147487447,9170147487456) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (12770447/33554432:ℚ) (2162911856495,2162911856520) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (24978289/33554432:ℚ) (6263658711040,6263658711063) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (187535/33554432:ℚ) (2689096531,2689096534) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (29172593/33554432:ℚ) (8010767517602,8010767517617) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw15,pw43,![pw206,pw207,pw208,pw209]⟩

private def shift_1100000 : Fin 3 → ℚ := ![(-13247/262144:ℚ), (5505025/8388608:ℚ), (44877/1048576:ℚ)]

private def mixed_1100000 : ℚ := (-589627/524288:ℚ)

private def form_1100000 : CornerBilinear := cornerBilinearOf 1 shift_1100000 mixed_1100000

private theorem check_1100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000) (cross:=mixed_1100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000) (ps:=profiles) box_1100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt26 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw59,pw58,pw46] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1100001 : RayRectangle := box_110000.half true true

private def pw210 := cornerPower qLo qHi (15353459/33554432:ℚ) (2896249919235,2896249919262) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (26589581/33554432:ℚ) (6916046877225,6916046877245) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (1423757/33554432:ℚ) (66824195695,66824195701) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw210,pw211,pw212,pw211]⟩

private def pw213 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_1100001 : Fin 3 → ℚ := ![(-543483/4194304:ℚ), (707973/1048576:ℚ), (-56941/524288:ℚ)]

private def mixed_1100001 : ℚ := (-16131/32768:ℚ)

private def form_1100001 : CornerBilinear := cornerBilinearOf 1 shift_1100001 mixed_1100001

private theorem check_1100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001) (cross:=mixed_1100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001) (ps:=profiles) box_1100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt30 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw46,pw31,pw213] (by decide +kernel) (gx:=gap8Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw214 := cornerPower qLo qHi (19829539/33554432:ℚ) (4344456841488,4344456841516) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (22113501/33554432:ℚ) (5163870692076,5163870692102) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (5336285/33554432:ℚ) (542488087856,542488087870) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (30502109/33554432:ℚ) (8597077007982,8597077007994) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw214,pw215,pw216,pw217]⟩

private def shift_110001 : Fin 3 → ℚ := ![(-395711/2097152:ℚ), (724345/1048576:ℚ), (-1495379/4194304:ℚ)]

private def mixed_110001 : ℚ := (254823/524288:ℚ)

private def form_110001 : CornerBilinear := cornerBilinearOf 1 shift_110001 mixed_110001

private theorem check_110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001) (cross:=mixed_110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001) (ps:=profiles) box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt15 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw179,pw58,pw20] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def pw218 := cornerPower qLo qHi (6295293/16777216:ℚ) (2114828752822,2114828752847) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (14676227/16777216:ℚ) (8089189328842,8089189328856) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (3837/16777216:ℚ) (16966117,16966120) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (12579075/16777216:ℚ) (6335295181543,6335295181565) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw43,pw15,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (15798315/33554432:ℚ) (3030377676031,3030377676058) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (30339029/33554432:ℚ) (8524339155209,8524339155221) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (978901/33554432:ℚ) (36903277373,36903277378) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (21950421/33554432:ℚ) (5103642639398,5103642639424) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw43,pw159,![pw222,pw223,pw224,pw225]⟩

private def shift_11001000 : Fin 3 → ℚ := ![(-119395/524288:ℚ), (3294205/4194304:ℚ), (-576195/1048576:ℚ)]

private def mixed_11001000 : ℚ := (41813/262144:ℚ)

private def form_11001000 : CornerBilinear := cornerBilinearOf 1 shift_11001000 mixed_11001000

private theorem check_11001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001000) (cross:=mixed_11001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001000) (ps:=profiles) box_11001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt35 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw32,pw140,pw45] (by decide +kernel) (gx:=gap10Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_11001001 : RayRectangle := box_1100100.half true true

private def pw226 := cornerPower qLo qHi (1155527/2097152:ℚ) (3888058187013,3888058187041) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1990201/2097152:ℚ) (9203840776028,9203840776036) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (155193/2097152:ℚ) (161358304024,161358304032) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1203769/2097152:ℚ) (4148456452645,4148456452673) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw226,pw227,pw228,pw229]⟩

private def shift_11001001 : Fin 3 → ℚ := ![(-4888039/2097152:ℚ), (16034443/16777216:ℚ), (-2104931/2097152:ℚ)]

private def mixed_11001001 : ℚ := (755983/131072:ℚ)

private def form_11001001 : CornerBilinear := cornerBilinearOf 1 shift_11001001 mixed_11001001

private theorem check_11001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001001) (cross:=mixed_11001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001001) (ps:=profiles) box_11001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw32,pw172,pw81] (by decide +kernel) (gx:=gap10Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw230 := cornerPower qLo qHi (10185245/16777216:ℚ) (4533795101445,4533795101472) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (14980579/16777216:ℚ) (8356677443196,8356677443209) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (2397667/16777216:ℚ) (457947826149,457947826161) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (10786275/16777216:ℚ) (4965093925533,4965093925559) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw230,pw231,pw232,pw233]⟩

private def shift_1100101 : Fin 3 → ℚ := ![(-193317/262144:ℚ), (3432041/4194304:ℚ), (-2584357/4194304:ℚ)]

private def mixed_1100101 : ℚ := (880815/524288:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 1 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt50 pt46 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw46,pw145,pw179] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw234 := cornerPower qLo qHi (24143859/33554432:ℚ) (5935268626761,5935268626785) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (26187789/33554432:ℚ) (6751139921006,6751139921027) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (9410573/33554432:ℚ) (1333179399243,1333179399264) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw234,pw235,pw236,pw235]⟩

private def shift_110011 : Fin 3 → ℚ := ![(-984487/4194304:ℚ), (11619579/16777216:ℚ), (-762719/2097152:ℚ)]

private def mixed_110011 : ℚ := (702711/1048576:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 1 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt51 pt47 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw59,pw90,pw125] (by decide +kernel) (gx:=gap9Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw237 := cornerPower qLo qHi (15008019/16777216:ℚ) (8380951406223,8380951406236) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (10157805/16777216:ℚ) (4514450889903,4514450889930) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (18546413/16777216:ℚ) (11722205102238,11722205102254) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw237,pw238,pw238,pw239]⟩

private def shift_1101 : Fin 3 → ℚ := ![(1015189/4194304:ℚ), (3988149/8388608:ℚ), (-541077/4194304:ℚ)]

private def mixed_1101 : ℚ := (486051/4194304:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 1 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt52 pt16 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw54,pw18,pw77] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half true false

private def pw240 := cornerPower qLo qHi (3255795/4194304:ℚ) (6693443525140,6693443525161) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (4084237/4194304:ℚ) (9587277915181,9587277915187) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (414221/4194304:ℚ) (254938045999,254938046008) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (1462797/4194304:ℚ) (1883293219837,1883293219861) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw43,pw183,![pw240,pw241,pw242,pw243]⟩

private def shift_1110000 : Fin 3 → ℚ := ![(2196633/2097152:ℚ), (13305159/16777216:ℚ), (-711305/1048576:ℚ)]

private def mixed_1110000 : ℚ := (-129601/131072:ℚ)

private def form_1110000 : CornerBilinear := cornerBilinearOf 1 shift_1110000 mixed_1110000

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000) (cross:=mixed_1110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000) (ps:=profiles) box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt42 pt50 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw91,pw31,pw112] (by decide +kernel) (gx:=gap10Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1110001 : RayRectangle := box_111000.half true true

private def pw244 := cornerPower qLo qHi (2003561/2097152:ℚ) (9301958772908,9301958772915) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (2190743/2097152:ℚ) (10716508285722,10716508285730) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (355735/2097152:ℚ) (600870860515,600870860529) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw43,pw0,![pw244,pw245,pw246,pw246]⟩

private def shift_1110001 : Fin 3 → ℚ := ![(608469/1048576:ℚ), (4821459/8388608:ℚ), (-1624473/4194304:ℚ)]

private def mixed_1110001 : ℚ := (-191839/524288:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 1 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw197,pw58,pw66] (by decide +kernel) (gx:=gap10Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def box_1110010 : RayRectangle := box_111001.half true false

private def pw247 := cornerPower qLo qHi (26408551/33554432:ℚ) (6841565193497,6841565193517) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (32311705/33554432:ℚ) (9419382620615,9419382620622) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (7145881/33554432:ℚ) (861767319747,861767319764) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (15534489/33554432:ℚ) (2950561450711,2950561450738) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw15,pw183,![pw247,pw248,pw249,pw250]⟩

private def shift_1110010 : Fin 3 → ℚ := ![(-44135/32768:ℚ), (572701/524288:ℚ), (-4883491/4194304:ℚ)]

private def mixed_1110010 : ℚ := (1519867/524288:ℚ)

private def form_1110010 : CornerBilinear := cornerBilinearOf 1 shift_1110010 mixed_1110010

private theorem check_1110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010) (cross:=mixed_1110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010) (ps:=profiles) box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt54 pt51 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw32,pw120,pw81] (by decide +kernel) (gx:=gap11Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_1110011 : RayRectangle := box_111001.half true true

private def pw251 := cornerPower qLo qHi (32996023/33554432:ℚ) (9737519209092,9737519209097) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (34112841/33554432:ℚ) (10265048571662,10265048571667) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (8947017/33554432:ℚ) (1230603072869,1230603072890) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw251,pw252,pw253,pw253]⟩

private def shift_1110011 : Fin 3 → ℚ := ![(3465529/2097152:ℚ), (7394327/16777216:ℚ), (-38733/131072:ℚ)]

private def mixed_1110011 : ℚ := (-72107/65536:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 1 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw20,pw90,pw67] (by decide +kernel) (gx:=gap11Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 true check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw254 := cornerPower qLo qHi (14112805/16777216:ℚ) (7602543724657,7602543724674) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (15247323/16777216:ℚ) (8593743340335,8593743340347) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (6858715/16777216:ℚ) (2422580975612,2422580975638) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (11053019/16777216:ℚ) (5161108795486,5161108795512) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw183,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_111010 : Fin 3 → ℚ := ![(-3491685/4194304:ℚ), (16168837/16777216:ℚ), (-3800067/4194304:ℚ)]

private def mixed_111010 : ℚ := (978155/524288:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 1 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt56 pt52 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw46,pw258,pw54] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw259 := cornerPower qLo qHi (8578855/8388608:ℚ) (10361833913240,10361833913246) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (8198361/8388608:ℚ) (9642934938105,9642934938111) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (4004057/8388608:ℚ) (3096894784934,3096894784961) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw259,pw260,pw261,pw261]⟩

private def shift_111011 : Fin 3 → ℚ := ![(884259/4194304:ℚ), (6720563/8388608:ℚ), (-1445415/2097152:ℚ)]

private def mixed_111011 : ℚ := (248831/524288:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 1 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw91,pw16,pw130] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw262 := cornerPower qLo qHi (17056431/16777216:ℚ) (10265058587366,10265058587371) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (12303697/16777216:ℚ) (6116887382650,6116887382673) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (16498001/16777216:ℚ) (9737509386527,9737509386531) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw183,![pw262,pw263,pw263,pw264]⟩

private def shift_11110 : Fin 3 → ℚ := ![(2546575/8388608:ℚ), (1659723/4194304:ℚ), (63813/2097152:ℚ)]

private def mixed_11110 : ℚ := (-15073/2097152:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt58 pt53 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw125,pw45,pw150] (by decide +kernel) (gx:=gap7Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def pw265 := cornerPower qLo qHi (32122901/33554432:ℚ) (9332296431359,9332296431366) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (26597355/33554432:ℚ) (6919252017910,6919252017930) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (18208747/33554432:ℚ) (3795248999989,3795249000017) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw183,pw183,![pw265,pw266,pw267,pw266]⟩

private def pw268 := cornerPower qLo qHi (8883367/8388608:ℚ) (10950805817886,10950805817896) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (7893849/8388608:ℚ) (9081451527589,9081451527598) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (5796697/8388608:ℚ) (5566712316607,5566712316632) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw183,pw0,![pw268,pw269,pw270,pw270]⟩

private def shift_111110 : Fin 3 → ℚ := ![(-1935179/1048576:ℚ), (7672769/4194304:ℚ), (-906749/524288:ℚ)]

private def mixed_111110 : ℚ := (2679243/1048576:ℚ)

private def form_111110 : CornerBilinear := cornerBilinearOf 1 shift_111110 mixed_111110

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110) (cross:=mixed_111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110) (ps:=profiles) box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw32,pw55,pw179] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_111111 : RayRectangle := box_11111.half false true

private def pw271 := cornerPower qLo qHi (38124615/33554432:ℚ) (12243201774101,12243201774121) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (28984249/33554432:ℚ) (7928949626712,7928949626727) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw271,pw272,pw272,pw272]⟩

private def shift_111111 : Fin 3 → ℚ := ![(4007901/4194304:ℚ), (-4554775/16777216:ℚ), (2587295/4194304:ℚ)]

private def mixed_111111 : ℚ := (-300593/524288:ℚ)

private def form_111111 : CornerBilinear := cornerBilinearOf 1 shift_111111 mixed_111111

private theorem check_111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111) (cross:=mixed_111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111) (ps:=profiles) box_111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt60 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw192,pw46,pw213,pw32] (by decide +kernel) (gx:=gap19Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (47/200:ℚ), (47/200:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (137/400:ℚ), (51/400:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (137/400:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(23/50:ℚ), (9/40:ℚ), (9/40:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (51/200:ℚ), (51/200:ℚ), (3/100:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (43/400:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (67/400:ℚ), (3/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(15177963/50000000:ℚ), (306550479/1000000000:ℚ), (389890261/1000000000:ℚ)], ![(288091999/1000000000:ℚ), (283049199/1000000000:ℚ), (214429401/500000000:ℚ)], ![(104759259/500000000:ℚ), (396936447/1000000000:ℚ), (78709007/200000000:ℚ)], ![(212044029/1000000000:ℚ), (357698021/1000000000:ℚ), (8605159/20000000:ℚ)], ![(300509239/1000000000:ℚ), (297789363/1000000000:ℚ), (200850699/500000000:ℚ)], ![(69471091/250000000:ℚ), (274673237/1000000000:ℚ), (447442399/1000000000:ℚ)], ![(48225867/250000000:ℚ), (398036843/1000000000:ℚ), (409059689/1000000000:ℚ)], ![(48225867/250000000:ℚ), (44731649/125000000:ℚ), (22462167/50000000:ℚ)]]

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


end HlawkaSeamLowStrip010Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(19/40:ℚ), (87/400:ℚ), (87/400:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (99/400:ℚ), (99/400:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (39/400:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (63/400:ℚ), (3/100:ℚ)], ![(193/400:ℚ), (27/80:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (21/100:ℚ), (21/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (69/800:ℚ), (69/800:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (57/400:ℚ), (3/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(298887871/1000000000:ℚ), (60134169/200000000:ℚ), (100110321/250000000:ℚ)], ![(273572201/1000000000:ℚ), (270607699/1000000000:ℚ), (4558201/10000000:ℚ)], ![(179692549/1000000000:ℚ), (26306309/62500000:ℚ), (399406507/1000000000:ℚ)], ![(182946937/1000000000:ℚ), (361546189/1000000000:ℚ), (227753437/500000000:ℚ)], ![(175301353/1000000000:ℚ), (210945103/500000000:ℚ), (402808441/1000000000:ℚ)], ![(294235591/1000000000:ℚ), (293917211/1000000000:ℚ), (205923599/500000000:ℚ)], ![(13254459/50000000:ℚ), (265114047/1000000000:ℚ), (469796773/1000000000:ℚ)], ![(44175909/250000000:ℚ), (82378231/200000000:ℚ), (411405209/1000000000:ℚ)], ![(84668467/500000000:ℚ), (10384459/25000000:ℚ), (207642353/500000000:ℚ)], ![(21157651/125000000:ℚ), (360768399/1000000000:ℚ), (469970393/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(11/25:ℚ), (47/200:ℚ), (47/200:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (53/200:ℚ), (53/200:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (137/400:ℚ), (51/400:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (137/400:ℚ), (3/16:ℚ), (3/100:ℚ)], ![(23/50:ℚ), (9/40:ℚ), (9/40:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (51/200:ℚ), (51/200:ℚ), (3/100:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (43/400:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (137/400:ℚ), (67/400:ℚ), (3/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(15177963/50000000:ℚ), (306550479/1000000000:ℚ), (389890261/1000000000:ℚ)], ![(288091999/1000000000:ℚ), (283049199/1000000000:ℚ), (214429401/500000000:ℚ)], ![(104759259/500000000:ℚ), (396936447/1000000000:ℚ), (78709007/200000000:ℚ)], ![(212044029/1000000000:ℚ), (357698021/1000000000:ℚ), (8605159/20000000:ℚ)], ![(300509239/1000000000:ℚ), (297789363/1000000000:ℚ), (200850699/500000000:ℚ)], ![(69471091/250000000:ℚ), (274673237/1000000000:ℚ), (447442399/1000000000:ℚ)], ![(48225867/250000000:ℚ), (398036843/1000000000:ℚ), (409059689/1000000000:ℚ)], ![(48225867/250000000:ℚ), (44731649/125000000:ℚ), (22462167/50000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip110Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip010Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

