-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_affine_wing_chart_1_group_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T15:31:29.179866+00:00
-- url     : https://prove2.me/submissions/1703de40-8fd4-4ac7-a12f-e8775f3f7166

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal Topology
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 30000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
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


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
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

private theorem rpow_curvature_absolute {p x : ℝ} (hp : 0≤p) (hp₁ : p≤3) (hx : x∈Icc (1:ℝ) 2) :
    |p*(p-1)*x^(p-2)|≤12 := by
  have hE : x^(p-2)≤2 := by
    have H := Real.rpow_le_rpow_of_exponent_le hx.1 (show p-2≤1 by linarith only [hp₁])
    rw [Real.rpow_one] at H
    exact H.trans hx.2
  have hXp : 0≤x^(p-2) := Real.rpow_nonneg (zero_le_one.trans hx.1) _
  have hP : |p-1|≤2 := abs_le.mpr ⟨by linarith only [hp],by linarith only [hp₁]⟩
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hXp]
  calc
    _ ≤ (3*2)*(2:ℝ) := mul_le_mul (mul_le_mul hp₁ hP (abs_nonneg _) (by norm_num)) hE hXp (by norm_num)
    _ = _ := by norm_num

private theorem rpow_parabola_convex {p σ : ℝ} (hp : 0≤p) (hp₁ : p≤3) (hs : |σ|≤1) :
    ConvexOn ℝ (Icc (1:ℝ) 2) (fun x => 6*x^2+σ*x^p) := by
  let f := fun x : ℝ => 6*x^2+σ*x^p
  let d := fun x : ℝ => 12*x+σ*(p*x^(p-1))
  let dd := fun x : ℝ => 12+σ*(p*(p-1)*x^(p-2))
  have hf (x : ℝ) (hx : 0<x) : HasDerivAt f (d x) x := by
    have H := (((hasDerivAt_id x).pow 2).const_mul (6:ℝ)).add
      ((Real.hasDerivAt_rpow_const (p:=p) (Or.inl hx.ne')).const_mul σ)
    convert H using 1 <;> first | rfl | dsimp [d]; simp [id_eq]; ring
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt d (dd x) x := by
    have H := ((hasDerivAt_id x).const_mul (12:ℝ)).add
      (((Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl hx.ne')).const_mul p).const_mul σ)
    convert H using 1 <;> first | rfl | dsimp [dd]; rw [show p-1-1=p-2 by ring]; ring
  have hCont : Continuous f := by
    unfold f
    exact (continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul (Real.continuous_rpow_const hp))
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hCont.continuousOn
      (fun x hx => (hf x (zero_lt_one.trans_le (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx => (hd x (zero_lt_one.trans_le (interior_subset hx).1)).hasDerivWithinAt)
  intro x hx
  have H := rpow_curvature_absolute hp hp₁ (interior_subset hx)
  have H' : |σ*(p*(p-1)*x^(p-2))|≤12 := by
    rw [abs_mul]
    exact (mul_le_mul hs H (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  change 0≤dd x
  dsimp [dd]
  linarith only [(abs_le.mp H').1]

theorem rpow_secant_mantissa {p a b θ : ℝ} (hp : 0≤p) (hp₁ : p≤3)
    (ha : a∈Icc (1:ℝ) 2) (hb : b∈Icc (1:ℝ) 2) (ht : 0≤θ) (ht' : θ≤1) :
    let s := θ*a^p+(1-θ)*b^p
    let e := 6*θ*(1-θ)*(b-a)^2
    s-e≤(θ*a+(1-θ)*b)^p ∧ (θ*a+(1-θ)*b)^p≤s+e := by
  have ht₂ : 0≤1-θ := sub_nonneg.mpr ht'
  have hsum : θ+(1-θ)=1 := by ring
  have h1 : |(1:ℝ)|≤1 := by norm_num
  have hN : |(-1:ℝ)|≤1 := by norm_num
  have HU := (rpow_parabola_convex hp hp₁ h1).2 ha hb ht ht₂ hsum
  have HL := (rpow_parabola_convex hp hp₁ hN).2 ha hb ht ht₂ hsum
  simp only [smul_eq_mul,one_mul,neg_one_mul] at HU HL
  have he : θ*(6*a^2)+(1-θ)*(6*b^2)-6*(θ*a+(1-θ)*b)^2=6*θ*(1-θ)*(b-a)^2 := by ring
  dsimp only
  exact ⟨by linarith only [HL,he],by linarith only [HU,he]⟩


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.natPower (I : RatInterval) (n : ℕ) : RatInterval := ⟨I.lo^n,I.hi^n⟩

def RatInterval.intPower (I : RatInterval) : ℤ → RatInterval
  | .ofNat n => I.natPower n
  | .negSucc n => (I.natPower (n+1)).reciprocal

theorem RatInterval.contains_natPower {I : RatInterval} {x : ℝ} (h : I.Contains x)
    (hp : 0≤I.lo) (n : ℕ) : (I.natPower n).Contains (x^n) := by
  unfold RatInterval.Contains RatInterval.natPower
  push_cast
  have hp' : (0:ℝ)≤I.lo := by exact_mod_cast hp
  exact ⟨pow_le_pow_left₀ hp' h.1 _,pow_le_pow_left₀ (hp'.trans h.1) h.2 _⟩

theorem RatInterval.contains_intPower {I : RatInterval} {x : ℝ} (h : I.Contains x)
    (hp : 0<I.lo) (k : ℤ) : (I.intPower k).Contains (x^k) := by
  cases k with
  | ofNat n => simpa [RatInterval.intPower] using RatInterval.contains_natPower h hp.le n
  | negSucc n =>
    have hInv := RatInterval.contains_reciprocal (RatInterval.contains_natPower h hp.le (n+1))
      (show 0<(I.natPower (n+1)).lo from pow_pos hp _)
    simpa [RatInterval.intPower,zpow_negSucc,one_div] using hInv

def powerGridPoint (n : ℕ) (i : Fin (n+1)) : ℚ := 1+(i.val:ℚ)/n

structure PowerGrid (n : ℕ) where
  data : Fin (n+1) → ℕ × ℕ

def PowerGrid.cert {n : ℕ} (grid : PowerGrid n) (i : Fin (n+1)) : PowerIntervalCertificate :=
  powerIntervalFromScaled (powerGridPoint n i) (grid.data i)

def PowerGrid.Valid {n : ℕ} (grid : PowerGrid n) (lo hi : ℚ) : Prop :=
  (∀ i,(grid.cert i).Valid (powerGridPoint n i) lo hi) ∧
    0<(grid.cert (Fin.last n)).values.lo

instance {n : ℕ} (grid : PowerGrid n) (lo hi : ℚ) : Decidable (grid.Valid lo hi) := by
  unfold PowerGrid.Valid
  infer_instance

structure MantissaCell (n : ℕ) where
  base : LogWitness
  index : Fin n

def MantissaCell.mantissa {n : ℕ} (c : MantissaCell n) : ℚ := (c.base.num:ℚ)/c.base.den
def MantissaCell.left {n : ℕ} (c : MantissaCell n) : ℚ := powerGridPoint n c.index.castSucc
def MantissaCell.right {n : ℕ} (c : MantissaCell n) : ℚ := powerGridPoint n c.index.succ
def MantissaCell.fraction {n : ℕ} (c : MantissaCell n) : ℚ := (c.right-c.mantissa)/(c.right-c.left)

def MantissaCell.Valid {n : ℕ} (c : MantissaCell n) (x : ℚ) : Prop :=
  c.base.Valid x ∧ c.left≤c.mantissa ∧ c.mantissa≤c.right

instance {n : ℕ} (c : MantissaCell n) (x : ℚ) : Decidable (c.Valid x) := by
  unfold MantissaCell.Valid
  infer_instance

def mantissaCell (n : ℕ) (h : 0<n) (x : ℚ) : MantissaCell n :=
  let a := logWitnessFor x
  let j := (((a.num:ℚ)/a.den-1)*(n:ℚ)).floor.toNat
  ⟨a,⟨min (n-1) j,(Nat.min_le_left _ _).trans_lt (Nat.sub_lt h (by decide))⟩⟩

def MantissaCell.secant {n : ℕ} (c : MantissaCell n) (grid : PowerGrid n) : RatInterval :=
  let l := (grid.cert c.index.castSucc).values.scale c.fraction
  let r := (grid.cert c.index.succ).values.scale (1-c.fraction)
  let join := l.add r
  let err := 6*c.fraction*(1-c.fraction)*(c.right-c.left)^2
  ⟨max 0 (join.lo-err),join.hi+err⟩

def MantissaCell.range {n : ℕ} (c : MantissaCell n) (grid : PowerGrid n) : RatInterval :=
  (c.secant grid).mul ((grid.cert (Fin.last n)).values.intPower c.base.shift)

private theorem powerGridPoint_mem {n : ℕ} (hn : 0<n) (i : Fin (n+1)) :
    ((powerGridPoint n i:ℚ):ℝ)∈Icc (1:ℝ) 2 := by
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hi : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi₀ : (0:ℝ)≤(i.val:ℝ) := Nat.cast_nonneg _
  unfold powerGridPoint
  push_cast
  exact ⟨by linarith only [div_nonneg hi₀ hN.le],by linarith only [(div_le_one hN).mpr hi]⟩

theorem PowerGrid.last_is_two {n : ℕ} (hn : 0<n) : powerGridPoint n (Fin.last n)=2 := by
  have hN : (0:ℚ)<n := by exact_mod_cast hn
  unfold powerGridPoint
  change 1+(n:ℚ)/n=2
  rw [div_self hN.ne']
  norm_num

theorem MantissaCell.secant_sound {n : ℕ} {x lo hi : ℚ} {q : ℝ} {grid : PowerGrid n}
    (c : MantissaCell n) (hc : c.Valid x) (hg : grid.Valid lo hi)
    (hn : 0<n) (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (c.secant grid).Contains ((c.mantissa:ℝ)^q) := by
  have cq : (0:ℝ)<q := lt_of_lt_of_le (by exact_mod_cast hlo) hql
  have hL : ((c.left:ℚ):ℝ)∈Icc (1:ℝ) 2 := powerGridPoint_mem hn c.index.castSucc
  have hR : ((c.right:ℚ):ℝ)∈Icc (1:ℝ) 2 := powerGridPoint_mem hn c.index.succ
  have hPos : c.left<c.right := by
    have hN : (0:ℚ)<n := by exact_mod_cast hn
    unfold MantissaCell.left MantissaCell.right powerGridPoint
    apply add_lt_add_right
    apply div_lt_div_of_pos_right _ hN
    exact_mod_cast Nat.lt_succ_self c.index.val
  have hΔ : 0<c.right-c.left := sub_pos.mpr hPos
  have hθ₀ : 0≤c.fraction := div_nonneg (sub_nonneg.mpr hc.2.2) hΔ.le
  have hθ₁ : c.fraction≤1 := (div_le_one hΔ).mpr (sub_le_sub_left hc.2.1 _)
  have hf : c.fraction*c.left+(1-c.fraction)*c.right=c.mantissa := by
    unfold MantissaCell.fraction
    field_simp [hΔ.ne']
    ring
  have hh := rpow_secant_mantissa (θ:=(c.fraction:ℝ)) cq.le hq₃ hL hR
    (by exact_mod_cast hθ₀) (by exact_mod_cast hθ₁)
  have hEq : (c.fraction:ℝ)*(c.left:ℝ)+(1-(c.fraction:ℝ))*(c.right:ℝ)=(c.mantissa:ℝ) := by exact_mod_cast hf
  dsimp only at hh
  rw [hEq] at hh
  have eL := PowerIntervalCertificate.sound (hg.1 c.index.castSucc) hlo hql hqh
  have eR := PowerIntervalCertificate.sound (hg.1 c.index.succ) hlo hql hqh
  have hLR := RatInterval.contains_add (RatInterval.contains_scale eL c.fraction)
    (RatInterval.contains_scale eR (1-c.fraction))
  simp only [Rat.cast_sub,Rat.cast_one] at hLR
  have hm : 0≤(c.mantissa:ℝ) :=
    (zero_le_one.trans hL.1).trans (by exact_mod_cast hc.2.1)
  unfold MantissaCell.secant RatInterval.Contains
  push_cast
  refine ⟨max_le (Real.rpow_nonneg hm _)
    ((sub_le_sub_right hLR.1 _).trans hh.1),?_⟩
  exact hh.2.trans (add_le_add hLR.2 (le_refl _))

theorem MantissaCell.sound {n : ℕ} {x lo hi : ℚ} {q : ℝ} {grid : PowerGrid n}
    (c : MantissaCell n) (hc : c.Valid x) (hg : grid.Valid lo hi)
    (hn : 0<n) (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (c.range grid).Contains ((x:ℝ)^q) := by
  have hS := MantissaCell.secant_sound c hc hg hn hlo hql hqh hq₃
  have hL : ((c.left:ℚ):ℝ)∈Icc (1:ℝ) 2 := powerGridPoint_mem hn c.index.castSucc
  have hm : 0≤(c.mantissa:ℝ) :=
    (zero_le_one.trans hL.1).trans (by exact_mod_cast hc.2.1)
  have e₂ := PowerIntervalCertificate.sound (hg.1 (Fin.last n)) hlo hql hqh
  rw [PowerGrid.last_is_two hn] at e₂
  have hTwo := RatInterval.contains_intPower e₂ hg.2 c.base.shift
  have hx : (x:ℝ)=(c.mantissa:ℝ)*(2:ℝ)^c.base.shift := by
    rw [hc.1.2.2.2]
    simp [LogWitness.rational,MantissaCell.mantissa]
  have hPow : ((2:ℝ)^c.base.shift)^q=((2:ℝ)^q)^c.base.shift := by
    rw [←Real.rpow_intCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,Real.rpow_mul (by norm_num),Real.rpow_intCast]
  rw [hx,Real.mul_rpow hm (zpow_nonneg (by norm_num) _),hPow]
  exact RatInterval.contains_mul hS hTwo

def PowerGrid.pointRange {n : ℕ} (grid : PowerGrid n) (hn : 0<n) (x : ℚ) : RatInterval :=
  if x=0 then RatInterval.point 0 else (mantissaCell n hn x).range grid

def PowerGrid.CheckPoint (n : ℕ) (hn : 0<n) (x : ℚ) : Prop := x=0 ∨ (mantissaCell n hn x).Valid x

instance (n : ℕ) (hn : 0<n) (x : ℚ) : Decidable (PowerGrid.CheckPoint n hn x) := by
  unfold PowerGrid.CheckPoint
  infer_instance

theorem PowerGrid.pointRange_sound {n : ℕ} {x lo hi : ℚ} {q : ℝ} {grid : PowerGrid n}
    (hn : 0<n) (hc : PowerGrid.CheckPoint n hn x) (hg : grid.Valid lo hi)
    (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (grid.pointRange hn x).Contains ((x:ℝ)^q) := by
  unfold PowerGrid.pointRange
  split_ifs with h
  · have hq : 0<q := lt_of_lt_of_le (by exact_mod_cast hlo) hql
    rw [h,Rat.cast_zero,Real.zero_rpow hq.ne']
    simpa using RatInterval.point_contains 0
  · exact (mantissaCell n hn x).sound (hc.resolve_left h) hg hn hlo hql hqh hq₃

def PowerGrid.intervalRange {n : ℕ} (grid : PowerGrid n) (hn : 0<n) (x : RatInterval) : RatInterval :=
  ⟨(grid.pointRange hn x.lo).lo,(grid.pointRange hn x.hi).hi⟩

theorem PowerGrid.intervalRange_sound {n : ℕ} {x : RatInterval} {lo hi : ℚ} {q y : ℝ} {grid : PowerGrid n}
    (hn : 0<n) (hx : 0≤x.lo) (hy : x.Contains y) (hl : PowerGrid.CheckPoint n hn x.lo)
    (hr : PowerGrid.CheckPoint n hn x.hi) (hg : grid.Valid lo hi)
    (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (grid.intervalRange hn x).Contains (y^q) := by
  have hq : 0≤q := (show (0:ℝ)≤lo by exact_mod_cast hlo.le).trans hql
  have hx' : (0:ℝ)≤x.lo := by exact_mod_cast hx
  have eL := PowerGrid.pointRange_sound (grid:=grid) hn hl hg hlo hql hqh hq₃
  have eR := PowerGrid.pointRange_sound (grid:=grid) hn hr hg hlo hql hqh hq₃
  exact ⟨eL.1.trans (Real.rpow_le_rpow hx' hy.1 hq),
    (Real.rpow_le_rpow (hx'.trans hy.1) hy.2 hq).trans eR.2⟩


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def fixedScale : ℕ := 10000000000000

theorem fixedScale_pos : 0<fixedScale := by decide

structure FixedInterval where
  lo : ℤ
  hi : ℤ

namespace FixedInterval

def rational (I : FixedInterval) : RatInterval :=
  ⟨(I.lo:ℚ)/(fixedScale:ℚ),(I.hi:ℚ)/(fixedScale:ℚ)⟩

def Contains (I : FixedInterval) (x : ℝ) : Prop :=
  (I.lo:ℝ)≤(fixedScale:ℝ)*x ∧ (fixedScale:ℝ)*x≤(I.hi:ℝ)

private theorem scale_positive : (0:ℝ)<fixedScale := by exact_mod_cast fixedScale_pos

theorem contains_iff {I : FixedInterval} {x : ℝ} : I.rational.Contains x ↔ I.Contains x := by
  unfold RatInterval.Contains rational Contains
  push_cast
  rw [div_le_iff₀ scale_positive,le_div_iff₀ scale_positive,mul_comm x]

def fromRational (I : RatInterval) : FixedInterval :=
  ⟨(I.lo.num*fixedScale)/(I.lo.den:ℤ),-((-I.hi.num*fixedScale)/(I.hi.den:ℤ))⟩

private theorem floorInt_le (a : ℤ) (b : ℕ) : ((a/(b:ℤ):ℤ):ℝ)≤(a:ℝ)/(b:ℝ) := by
  have h := Int.floor_le ((a:ℚ)/(b:ℚ))
  rw [Rat.floor_intCast_div_natCast] at h
  exact_mod_cast h

private theorem le_ceilInt (a : ℤ) (b : ℕ) : (a:ℝ)/(b:ℝ)≤((-((-a)/(b:ℤ)):ℤ):ℝ) := by
  have h := neg_le_neg (floorInt_le (-a) b)
  push_cast at h ⊢
  simpa only [neg_div,neg_neg] using h

theorem contains_fromRational {I : RatInterval} {x : ℝ} (h : I.Contains x) :
    (fromRational I).Contains x := by
  have hl : (I.lo.num:ℝ)/(I.lo.den:ℝ)=(I.lo:ℝ) := by exact_mod_cast I.lo.num_div_den
  have hh : (I.hi.num:ℝ)/(I.hi.den:ℝ)=(I.hi:ℝ) := by exact_mod_cast I.hi.num_div_den
  refine ⟨?_,?_⟩
  · calc
      (fromRational I).lo ≤ ((I.lo.num*(fixedScale:ℤ):ℤ):ℝ)/(I.lo.den:ℝ) := floorInt_le _ _
      _ = (fixedScale:ℝ)*(I.lo:ℝ) := by push_cast; rw [mul_comm (I.lo.num:ℝ),mul_div_assoc,hl]
      _ ≤ (fixedScale:ℝ)*x := mul_le_mul_of_nonneg_left h.1 scale_positive.le
  · calc
      (fixedScale:ℝ)*x ≤ (fixedScale:ℝ)*(I.hi:ℝ) := mul_le_mul_of_nonneg_left h.2 scale_positive.le
      _ = ((I.hi.num*(fixedScale:ℤ):ℤ):ℝ)/(I.hi.den:ℝ) := by
        push_cast
        rw [mul_comm (I.hi.num:ℝ),mul_div_assoc,hh]
      _ ≤ (fromRational I).hi := by
        simpa only [fromRational,neg_mul] using le_ceilInt (I.hi.num*fixedScale) I.hi.den

def add (I J : FixedInterval) : FixedInterval := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : FixedInterval) : FixedInterval := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : FixedInterval) : FixedInterval := ⟨-I.hi,-I.lo⟩

theorem contains_add {I J : FixedInterval} {x y : ℝ} (h : I.Contains x) (k : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add,mul_add] using ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem contains_sub {I J : FixedInterval} {x y : ℝ} (h : I.Contains x) (k : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub,mul_sub] using ⟨sub_le_sub h.1 k.2,sub_le_sub h.2 k.1⟩

theorem contains_neg {I : FixedInterval} {x : ℝ} (h : I.Contains x) : I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg,mul_neg] using ⟨neg_le_neg h.2,neg_le_neg h.1⟩

def absolute (I : FixedInterval) : FixedInterval := ⟨max 0 (max I.lo (-I.hi)),max (-I.lo) I.hi⟩

theorem contains_absolute {I : FixedInterval} {x : ℝ} (h : I.Contains x) : I.absolute.Contains |x| := by
  have hEq : |(fixedScale:ℝ)*x|=(fixedScale:ℝ)*|x| := by rw [abs_mul,abs_of_pos scale_positive]
  unfold Contains absolute
  push_cast
  rw [←hEq]
  exact ⟨max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _)) ((neg_le_neg h.2).trans (neg_le_abs _))),
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using h.1),h.2.trans (le_max_right _ _)⟩⟩

private def productsLo (I J : FixedInterval) : ℤ :=
  min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))

private def productsHi (I J : FixedInterval) : ℤ :=
  max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))

def mul (I J : FixedInterval) : FixedInterval :=
  ⟨productsLo I J/fixedScale,-((-productsHi I J)/fixedScale)⟩

private theorem contains_products {I J : FixedInterval} {x y : ℝ}
    (hx : (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)) (hy : (J.lo:ℝ)≤y ∧ y≤(J.hi:ℝ)) :
    ((productsLo I J:ℤ):ℝ)≤x*y ∧ x*y≤((productsHi I J:ℤ):ℝ) := by
  have h (a : ℝ) : min (a*(J.lo:ℝ)) (a*(J.hi:ℝ))≤a*y ∧
      a*y≤max (a*(J.lo:ℝ)) (a*(J.hi:ℝ)) := by
    rcases le_total 0 a with ha | ha
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 ha),
        (mul_le_mul_of_nonneg_left hy.2 ha).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 ha),
        (mul_le_mul_of_nonpos_left hy.1 ha).trans (le_max_left _ _)⟩
  unfold productsLo productsHi
  push_cast
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans ((h _).1.trans (mul_le_mul_of_nonneg_right hx.1 hy)),
      (mul_le_mul_of_nonneg_right hx.2 hy).trans ((h _).2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans ((h _).1.trans (mul_le_mul_of_nonpos_right hx.2 hy)),
      (mul_le_mul_of_nonpos_right hx.1 hy).trans ((h _).2.trans (le_max_left _ _))⟩

theorem contains_mul {I J : FixedInterval} {x y : ℝ} (h : I.Contains x) (k : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  have H := contains_products h k
  have hE : ((fixedScale:ℝ)*x)*((fixedScale:ℝ)*y)=(fixedScale:ℝ)*((fixedScale:ℝ)*(x*y)) := by ring
  rw [hE] at H
  unfold Contains mul
  exact ⟨(floorInt_le _ _).trans ((div_le_iff₀ scale_positive).mpr (by simpa only [mul_comm] using H.1)),
    ((le_div_iff₀ scale_positive).mpr (by simpa only [mul_comm] using H.2)).trans (le_ceilInt _ _)⟩

def divPos (I J : FixedInterval) : FixedInterval :=
  let L := I.lo*fixedScale
  let U := -(I.hi*fixedScale)
  ⟨min (L/J.lo) (L/J.hi),max (-(U/J.lo)) (-(U/J.hi))⟩

theorem contains_divPos {I J : FixedInterval} {x y : ℝ}
    (h : I.Contains x) (k : J.Contains y) (hj : 0<J.lo) : (I.divPos J).Contains (x/y) := by
  have hl : (0:ℝ)<J.lo := by exact_mod_cast hj
  have hy : (0:ℝ)<(fixedScale:ℝ)*y := hl.trans_le k.1
  have hu : (0:ℝ)<J.hi := hy.trans_le k.2
  have hyl : (0:ℝ)<y := pos_of_mul_pos_right hy scale_positive.le
  have ratio (t : ℤ) (b : ℤ) (hp : 0<b) :
      (((t*fixedScale)/b:ℤ):ℝ)≤(fixedScale:ℝ)*(t:ℝ)/(b:ℝ) ∧
       (fixedScale:ℝ)*(t:ℝ)/(b:ℝ)≤(((-((-(t*fixedScale))/b)):ℤ):ℝ) := by
    have hb : (b.toNat:ℤ)=b := Int.toNat_of_nonneg hp.le
    have hL := floorInt_le (t*fixedScale) b.toNat
    have hU := le_ceilInt (t*fixedScale) b.toNat
    rw [hb] at hL hU
    have hb' : (b.toNat:ℝ)=(b:ℝ) := by exact_mod_cast hb
    push_cast at hL hU
    rw [hb',mul_comm (t:ℝ)] at hL hU
    exact ⟨hL,by simpa only [Int.cast_neg] using hU⟩
  have anti (a b c : ℝ) (ha : a≤0) (hb : 0<b) (hbc : b≤c) : a/b≤a/c := by
    have H := neg_le_neg (div_le_div_of_nonneg_left (neg_nonneg.mpr ha) hb hbc)
    simpa only [neg_div,neg_neg] using H
  have hL : min ((I.lo:ℝ)/(J.lo:ℝ)) ((I.lo:ℝ)/(J.hi:ℝ))≤x/y := by
    have hf : ((I.lo:ℝ)/((fixedScale:ℝ)*y))≤x/y := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ scale_positive).mpr (by simpa [mul_comm] using h.1)) hyl.le
    rcases le_total 0 (I.lo:ℝ) with hpos | hneg
    · exact (min_le_right _ _).trans ((div_le_div_of_nonneg_left hpos hy k.2).trans hf)
    · exact (min_le_left _ _).trans ((anti _ _ _ hneg hl k.1).trans hf)
  have hU : x/y≤max ((I.hi:ℝ)/(J.lo:ℝ)) ((I.hi:ℝ)/(J.hi:ℝ)) := by
    have hf : x/y≤((I.hi:ℝ)/((fixedScale:ℝ)*y)) := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ scale_positive).mpr (by simpa [mul_comm] using h.2)) hyl.le
    rcases le_total 0 (I.hi:ℝ) with hpos | hneg
    · exact hf.trans ((div_le_div_of_nonneg_left hpos hl k.1).trans (le_max_left _ _))
    · exact hf.trans ((anti _ _ _ hneg hy k.2).trans (le_max_right _ _))
  unfold Contains divPos
  push_cast
  have hs := scale_positive.le
  constructor
  · have H := mul_le_mul_of_nonneg_left hL hs
    rw [mul_min_of_nonneg _ _ hs] at H
    exact (min_le_min (by simpa only [mul_div_assoc] using (ratio I.lo J.lo hj).1)
      (by simpa only [mul_div_assoc] using (ratio I.lo J.hi (by exact_mod_cast hu)).1)).trans H
  · have H := mul_le_mul_of_nonneg_left hU hs
    rw [mul_max_of_nonneg _ _ hs] at H
    exact H.trans (max_le_max (by simpa only [mul_div_assoc,Int.cast_neg] using (ratio I.hi J.lo hj).2)
      (by simpa only [mul_div_assoc,Int.cast_neg] using (ratio I.hi J.hi (by exact_mod_cast hu)).2))

end FixedInterval


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def dyadicGridShift (i : Fin 67) : ℤ := (i.val:ℤ)-50

structure ExponentGrid (n : ℕ) where
  mantissas : PowerGrid n
  scales : Fin 67 → ℕ × ℕ

namespace ExponentGrid

def scaleCert {n : ℕ} (G : ExponentGrid n) (i : Fin 67) : PowerIntervalCertificate :=
  powerIntervalFromScaled ((2:ℚ)^dyadicGridShift i) (G.scales i)

def Valid {n : ℕ} (G : ExponentGrid n) (lo hi : ℚ) : Prop :=
  G.mantissas.Valid lo hi ∧ ∀ i,(G.scaleCert i).Valid ((2:ℚ)^dyadicGridShift i) lo hi

instance {n : ℕ} (G : ExponentGrid n) (lo hi : ℚ) : Decidable (G.Valid lo hi) := by
  unfold Valid
  infer_instance

def shiftIndex (k : ℤ) : Fin 67 :=
  ⟨min 66 (k+50).toNat,(Nat.min_le_left _ _).trans_lt (by decide)⟩

def CheckPoint (n : ℕ) (hn : 0<n) (x : ℚ) : Prop :=
  x=0 ∨ let c := mantissaCell n hn x
    c.Valid x ∧ dyadicGridShift (shiftIndex c.base.shift)=c.base.shift

instance (n : ℕ) (hn : 0<n) (x : ℚ) : Decidable (CheckPoint n hn x) := by
  unfold CheckPoint
  infer_instance

def scaleData {n : ℕ} (G : ExponentGrid n) (i : Fin 67) : FixedInterval :=
  let t := G.scales i
  ⟨t.1,t.2⟩

private theorem scaleData_is_cert {n : ℕ} (G : ExponentGrid n) (i : Fin 67) :
    (G.scaleData i).rational=(G.scaleCert i).values := by
  simp [scaleData,scaleCert,FixedInterval.rational,powerIntervalFromScaled,packedPowerScale,fixedScale]

def pointRange {n : ℕ} (G : ExponentGrid n) (hn : 0<n) (x : ℚ) : FixedInterval :=
  if x=0 then ⟨0,0⟩ else
    let c := mantissaCell n hn x
    (FixedInterval.fromRational (c.secant G.mantissas)).mul (G.scaleData (shiftIndex c.base.shift))

theorem pointRange_sound {n : ℕ} {G : ExponentGrid n} {x lo hi : ℚ} {q : ℝ}
    (hn : 0<n) (hx : CheckPoint n hn x) (hG : G.Valid lo hi)
    (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (G.pointRange hn x).Contains ((x:ℝ)^q) := by
  unfold pointRange
  split_ifs with hz
  · have hq : 0<q := lt_of_lt_of_le (by exact_mod_cast hlo) hql
    simp [hz,Real.zero_rpow hq.ne',FixedInterval.Contains]
  · let c := mantissaCell n hn x
    let i := shiftIndex c.base.shift
    obtain ⟨hx₁,hx₂⟩ := hx.resolve_left hz
    have hC := FixedInterval.contains_fromRational
      (MantissaCell.secant_sound c hx₁ hG.1 hn hlo hql hqh hq₃)
    have hS' := PowerIntervalCertificate.sound (hG.2 i) hlo hql hqh
    rw [show dyadicGridShift i=c.base.shift from hx₂] at hS'
    push_cast at hS'
    have hS : (G.scaleData i).Contains (((2:ℝ)^c.base.shift)^q) := by
      apply FixedInterval.contains_iff.mp
      rw [scaleData_is_cert]
      exact hS'
    have hEq : (x:ℝ)=(c.mantissa:ℝ)*(2:ℝ)^c.base.shift := by
      rw [hx₁.1.2.2.2]
      simp [c,LogWitness.rational,MantissaCell.mantissa]
    have hm : (0:ℝ)≤c.mantissa := by unfold MantissaCell.mantissa; positivity
    rw [hEq,Real.mul_rpow hm (zpow_nonneg (by norm_num) _)]
    exact FixedInterval.contains_mul hC hS

def intervalRange {n : ℕ} (G : ExponentGrid n) (hn : 0<n) (x : RatInterval) : FixedInterval :=
  ⟨(G.pointRange hn x.lo).lo,(G.pointRange hn x.hi).hi⟩

theorem intervalRange_sound {n : ℕ} {G : ExponentGrid n} {x : RatInterval} {lo hi : ℚ} {q y : ℝ}
    (hn : 0<n) (hx : 0≤x.lo) (hy : x.Contains y) (hl : CheckPoint n hn x.lo)
    (hr : CheckPoint n hn x.hi) (hG : G.Valid lo hi)
    (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (G.intervalRange hn x).Contains (y^q) := by
  have hq : (0:ℝ)≤q := (by exact_mod_cast hlo.le : (0:ℝ)≤lo).trans hql
  have hx' : (0:ℝ)≤x.lo := by exact_mod_cast hx
  have hL := pointRange_sound hn hl hG hlo hql hqh hq₃
  have hR := pointRange_sound hn hr hG hlo hql hqh hq₃
  have hS : (0:ℝ)≤fixedScale := by positivity
  exact ⟨hL.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx' hy.1 hq) hS),
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx'.trans hy.1) hy.2 hq) hS).trans hR.2⟩

end ExponentGrid


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CheckedInterval where
  fixed : FixedInterval
  ok : Bool

namespace CheckedInterval

def range (a : CheckedInterval) : RatInterval := a.fixed.rational
def Bounds (a : CheckedInterval) (x : ℝ) : Prop := a.ok=true → a.range.Contains x
def input (a : RatInterval) : CheckedInterval := ⟨FixedInterval.fromRational a,true⟩
def point (a : ℚ) : CheckedInterval := input (RatInterval.point a)

private theorem and_true {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  simpa only [Bool.and_eq_true] using h

instance : Add CheckedInterval := ⟨fun a b => ⟨a.fixed.add b.fixed,a.ok && b.ok⟩⟩
instance : Sub CheckedInterval := ⟨fun a b => ⟨a.fixed.sub b.fixed,a.ok && b.ok⟩⟩
instance : Mul CheckedInterval := ⟨fun a b => ⟨a.fixed.mul b.fixed,a.ok && b.ok⟩⟩
instance : Div CheckedInterval := ⟨fun a b => ⟨a.fixed.divPos b.fixed,(a.ok && b.ok) && decide (0<b.fixed.lo)⟩⟩

def absolute (a : CheckedInterval) : CheckedInterval := ⟨a.fixed.absolute,a.ok⟩
def square (a : CheckedInterval) : CheckedInterval := a.absolute*a.absolute

theorem input_bounds {I : RatInterval} {x : ℝ} (h : I.Contains x) : (input I).Bounds x :=
  fun _ => FixedInterval.contains_iff.mpr (FixedInterval.contains_fromRational h)
theorem point_bounds (a : ℚ) : (point a).Bounds (a:ℝ) := input_bounds (RatInterval.point_contains a)

private theorem fixed_bounds {a : CheckedInterval} {x : ℝ} (h : a.Bounds x) (ha : a.ok=true) : a.fixed.Contains x :=
  FixedInterval.contains_iff.mp (h ha)

theorem add_bounds {a b : CheckedInterval} {x y : ℝ} (ha : a.Bounds x) (hb : b.Bounds y) :
    (a+b).Bounds (x+y) := by
  intro h
  have hh := and_true h
  exact FixedInterval.contains_iff.mpr (FixedInterval.contains_add (fixed_bounds ha hh.1) (fixed_bounds hb hh.2))

theorem sub_bounds {a b : CheckedInterval} {x y : ℝ} (ha : a.Bounds x) (hb : b.Bounds y) :
    (a-b).Bounds (x-y) := by
  intro h
  have hh := and_true h
  exact FixedInterval.contains_iff.mpr (FixedInterval.contains_sub (fixed_bounds ha hh.1) (fixed_bounds hb hh.2))

theorem mul_bounds {a b : CheckedInterval} {x y : ℝ} (ha : a.Bounds x) (hb : b.Bounds y) :
    (a*b).Bounds (x*y) := by
  intro h
  have hh := and_true h
  exact FixedInterval.contains_iff.mpr (FixedInterval.contains_mul (fixed_bounds ha hh.1) (fixed_bounds hb hh.2))

theorem div_bounds {a b : CheckedInterval} {x y : ℝ} (ha : a.Bounds x) (hb : b.Bounds y) :
    (a/b).Bounds (x/y) := by
  intro h
  have hh := and_true h
  have hh' := and_true hh.1
  exact FixedInterval.contains_iff.mpr (FixedInterval.contains_divPos (fixed_bounds ha hh'.1)
    (fixed_bounds hb hh'.2) (of_decide_eq_true hh.2))

theorem absolute_bounds {a : CheckedInterval} {x : ℝ} (ha : a.Bounds x) :
    a.absolute.Bounds |x| :=
  fun h => FixedInterval.contains_iff.mpr (FixedInterval.contains_absolute (fixed_bounds ha h))

theorem square_bounds {a : CheckedInterval} {x : ℝ} (ha : a.Bounds x) : a.square.Bounds (x^2) := by
  simpa only [square,←pow_two,sq_abs] using mul_bounds (absolute_bounds ha) (absolute_bounds ha)

def power {n : ℕ} (grid : ExponentGrid n) (hn : 0<n) (a : CheckedInterval) : CheckedInterval :=
  ⟨grid.intervalRange hn a.range,((a.ok && decide (0≤a.range.lo)) &&
    decide (ExponentGrid.CheckPoint n hn a.range.lo)) && decide (ExponentGrid.CheckPoint n hn a.range.hi)⟩

theorem power_bounds {n : ℕ} {grid : ExponentGrid n} {lo hi : ℚ} {p x : ℝ} {a : CheckedInterval}
    (hn : 0<n) (hg : grid.Valid lo hi) (hlo : 0<lo) (hl : (lo:ℝ)≤p) (hh : p≤(hi:ℝ))
    (h3 : p≤3) (ha : a.Bounds x) : (power grid hn a).Bounds (x^p) := by
  intro h
  have r := and_true h
  have l := and_true r.1
  have a' := and_true l.1
  exact FixedInterval.contains_iff.mpr
    (ExponentGrid.intervalRange_sound hn (of_decide_eq_true a'.2) (ha a'.1)
      (of_decide_eq_true l.2) (of_decide_eq_true r.2) hg hlo hl hh h3)

def signedEnd {n : ℕ} (grid : ExponentGrid n) (hn : 0<n) (t : ℚ) : CheckedInterval :=
  let I := grid.pointRange hn |t|
  ⟨if 0≤t then I else I.neg,decide (ExponentGrid.CheckPoint n hn |t|)⟩

theorem signedEnd_bounds {n : ℕ} {grid : ExponentGrid n} {lo hi t : ℚ} {q : ℝ}
    (hn : 0<n) (hg : grid.Valid lo hi) (hlo : 0<lo) (hl : (lo:ℝ)≤q-1) (hh : q-1≤(hi:ℝ))
    (h3 : q-1≤3) : (signedEnd grid hn t).Bounds (signedMoment q (t:ℝ)) := by
  intro h
  have H := ExponentGrid.pointRange_sound (G:=grid) hn (of_decide_eq_true h) hg hlo hl hh h3
  apply FixedInterval.contains_iff.mpr
  unfold signedEnd signedMoment
  by_cases ht : 0≤t
  · have ht' : (0:ℝ)≤t := by exact_mod_cast ht
    simp only [if_pos ht,if_pos ht']
    simpa only [abs_of_nonneg ht] using H
  · have ht' : ¬(0:ℝ)≤t := by exact_mod_cast ht
    simp only [if_neg ht,if_neg ht']
    simpa only [abs_of_neg (lt_of_not_ge ht),Rat.cast_neg] using FixedInterval.contains_neg H

def signed {n : ℕ} (grid : ExponentGrid n) (hn : 0<n) (a : CheckedInterval) : CheckedInterval :=
  let L := signedEnd grid hn a.range.lo
  let R := signedEnd grid hn a.range.hi
  ⟨⟨L.fixed.lo,R.fixed.hi⟩,(a.ok && L.ok) && R.ok⟩

theorem signed_bounds {n : ℕ} {grid : ExponentGrid n} {lo hi : ℚ} {q x : ℝ} {a : CheckedInterval}
    (hn : 0<n) (hg : grid.Valid lo hi) (hlo : 0<lo) (hl : (lo:ℝ)≤q-1) (hh : q-1≤(hi:ℝ))
    (h3 : q-1≤3) (hq : 1≤q) (ha : a.Bounds x) : (signed grid hn a).Bounds (signedMoment q x) := by
  intro h
  have r := and_true h
  have l := and_true r.1
  have H := ha l.1
  have LL := signedEnd_bounds hn hg hlo hl hh h3 l.2
  have RR := signedEnd_bounds hn hg hlo hl hh h3 r.2
  have M := signedMoment_mono hq
  exact ⟨LL.1.trans (M H.1),(M H.2).trans RR.2⟩

end CheckedInterval

end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

def faceWeights (a b : ℝ) : Fin 3 → ℝ := ![a,b,1-a-b]
def faceDirection (a b : ℝ) : Fin 3 → ℝ := ![a,b,-a-b]

def faceCentered (u : Fin 3 → ℝ) (i : Fin 3) : ℝ := 3*u i-1
def faceQuadratic (u : Fin 3 → ℝ) : ℝ := ∑ i,(faceCentered u i)^2
def faceQuadraticSlope (u du : Fin 3 → ℝ) : ℝ := 6*(∑ i,faceCentered u i*du i)

noncomputable def cubicFaceBudget (c1 c3 c2 : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1/3+(c1+c3*faceQuadratic u)*faceCentered u i+c2*((faceCentered u i)^2-faceQuadratic u/3)

noncomputable def cubicFaceSlope (c1 c3 c2 : ℝ) (u du : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (c1+c3*faceQuadratic u)*(3*du i)+c3*faceQuadraticSlope u du*faceCentered u i+
    c2*(6*faceCentered u i*du i-faceQuadraticSlope u du/3)

theorem cubicFaceBudget_mass {u : Fin 3 → ℝ} (hu : ∑ i,u i=1) (c1 c3 c2 : ℝ) :
    ∑ i,cubicFaceBudget c1 c3 c2 u i=1 := by
  have hZ : ∑ i,faceCentered u i=0 := by
    simp [Fin.sum_univ_three,faceCentered] at hu ⊢
    linarith only [hu]
  unfold cubicFaceBudget
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hZ,mul_zero,add_zero]
  change (∑ _ : Fin 3,(1:ℝ)/3)+c2*((∑ i,(faceCentered u i)^2)-(∑ _ : Fin 3,faceQuadratic u/3))=1
  simp only [Fin.sum_univ_three,faceQuadratic]
  ring

theorem cubicFaceBudget_continuous (c1 c3 c2 : ℝ) : Continuous (cubicFaceBudget c1 c3 c2) := by
  apply continuous_pi
  intro i
  simp only [cubicFaceBudget,faceQuadratic,faceCentered]
  fun_prop

theorem hasDerivAt_cubicFaceBudget {u : ℝ → Fin 3 → ℝ} {du : Fin 3 → ℝ} {s : ℝ}
    (hu : ∀ i,HasDerivAt (fun t => u t i) (du i) s) (c1 c3 c2 : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => cubicFaceBudget c1 c3 c2 (u t) i)
      (cubicFaceSlope c1 c3 c2 (u s) du i) s := by
  have hZ (j : Fin 3) : HasDerivAt (fun t => faceCentered (u t) j) (3*du j) s := by
    unfold faceCentered
    exact ((hu j).const_mul 3).sub_const 1
  have hQ : HasDerivAt (fun t => faceQuadratic (u t)) (faceQuadraticSlope (u s) du) s := by
    unfold faceQuadratic faceQuadraticSlope
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum (u:=Finset.univ)
    intro j _
    convert (hZ j).pow 2 using 1 <;> first | rfl | simp <;> ring
  have h := (((hQ.const_mul c3).const_add c1).mul (hZ i)).const_add ((1:ℝ)/3)
  have h' := (((hZ i).pow 2).sub (hQ.div_const 3)).const_mul c2
  convert h.add h' using 1 <;> first | rfl | unfold cubicFaceSlope; simp; ring

noncomputable def variationR (q : ℝ) : ℝ := 1/(q-1)
noncomputable def variationP (q : ℝ) : ℝ := variationR q+1

theorem variationR_gt_one {q : ℝ} (h₁ : 1<q) (h₂ : q<2) : 1<variationR q := by
  unfold variationR
  apply (lt_div_iff₀ (sub_pos.mpr h₁)).mpr
  linarith only [h₂]

theorem variationP_eq {q : ℝ} (hq : 1<q) : q*variationR q=variationP q := by
  unfold variationP variationR
  field_simp [sub_ne_zero.mpr hq.ne']
  ring

noncomputable def firstVariationU (u : Fin 3 → ℝ) (i j : Fin 3) (t : ℝ) : ℝ := t*u i/u j
noncomputable def firstVariationV (u : Fin 3 → ℝ) (i k : Fin 3) (t : ℝ) : ℝ := (1-t)*u i/u k

noncomputable def variationMargin (q c1 c3 c2 : ℝ) (i j k : Fin 3)
    (u : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  let β := cubicFaceBudget c1 c3 c2 u
  β i+β j*U^(variationP q)+β k*V^(variationP q)-moment q (U^(variationR q)+V^(variationR q)-1)

noncomputable def firstVariationU_slope (u du : Fin 3 → ℝ) (i j : Fin 3) (t dt : ℝ) : ℝ :=
  (dt*u i+t*du i-firstVariationU u i j t*du j)/u j
noncomputable def firstVariationV_slope (u du : Fin 3 → ℝ) (i k : Fin 3) (t dt : ℝ) : ℝ :=
  ((-dt)*u i+(1-t)*du i-firstVariationV u i k t*du k)/u k

noncomputable def variationSlope (q c1 c3 c2 : ℝ) (i j k : Fin 3)
    (u du : Fin 3 → ℝ) (t dt : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  let X := U^(variationR q)+V^(variationR q)-1
  let φ := signedMoment q X
  let β := cubicFaceBudget c1 c3 c2 u
  let dβ := cubicFaceSlope c1 c3 c2 u du
  let fU := variationP q*(β j*U-φ)*U^(variationR q-1)
  let fV := variationP q*(β k*V-φ)*V^(variationR q-1)
  dβ i+dβ j*U^(variationP q)+dβ k*V^(variationP q)+
    fU*firstVariationU_slope u du i j t dt+fV*firstVariationV_slope u du i k t dt

noncomputable def faceMarginWith (q : ℝ) (β : Fin 3 → ℝ) (i j k : Fin 3)
    (u : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  β i+β j*U^(variationP q)+β k*V^(variationP q)-moment q (U^(variationR q)+V^(variationR q)-1)

noncomputable def faceSlopeWith (q : ℝ) (β dβ : Fin 3 → ℝ) (i j k : Fin 3)
    (u du : Fin 3 → ℝ) (t dt : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  let X := U^(variationR q)+V^(variationR q)-1
  let φ := signedMoment q X
  let fU := variationP q*(β j*U-φ)*U^(variationR q-1)
  let fV := variationP q*(β k*V-φ)*V^(variationR q-1)
  dβ i+dβ j*U^(variationP q)+dβ k*V^(variationP q)+
    fU*firstVariationU_slope u du i j t dt+fV*firstVariationV_slope u du i k t dt

theorem hasDerivAt_faceMarginWith {q : ℝ} {i j k : Fin 3}
    {u : ℝ → Fin 3 → ℝ} {du : Fin 3 → ℝ} {t : ℝ → ℝ} {dt s : ℝ}
    {β : ℝ → Fin 3 → ℝ} {dβ : Fin 3 → ℝ}
    (hq : 1<q) (hq₂ : q<2) (hU : ∀ i, HasDerivAt (fun t' => u t' i) (du i) s)
    (hβ : ∀ i, HasDerivAt (fun t' => β t' i) (dβ i) s)
    (hT : HasDerivAt t dt s) (hWeights : ∀ i,0<u s i) (ht0 : 0≤t s) (ht1 : t s≤1) :
    HasDerivAt (fun z => faceMarginWith q (β z) i j k (u z) (t z))
      (faceSlopeWith q (β s) dβ i j k (u s) du (t s) dt) s := by
  let r := variationR q
  let p := variationP q
  let U (z : ℝ) := firstVariationU (u z) i j (t z)
  let V (z : ℝ) := firstVariationV (u z) i k (t z)
  let dU := firstVariationU_slope (u s) du i j (t s) dt
  let dV := firstVariationV_slope (u s) du i k (t s) dt
  let X (z : ℝ) := (U z)^r+(V z)^r-1
  have hj := (hWeights j).ne'
  have hk := (hWeights k).ne'
  have hDU : HasDerivAt U dU s := by
    have H := (hT.mul (hU i)).div (hU j) hj
    convert H using 1 <;> first | rfl |
      unfold dU firstVariationU_slope firstVariationU; simp only [Pi.mul_apply]; field_simp [hj] <;> ring
  have hDV : HasDerivAt V dV s := by
    have hT' := (hasDerivAt_const s (1:ℝ)).sub hT
    have H := (hT'.mul (hU i)).div (hU k) hk
    convert H using 1 <;> first | rfl |
      unfold dV firstVariationV_slope firstVariationV; simp only [Pi.mul_apply,Pi.sub_apply]; field_simp [hk] <;> ring
  have hr : 1<r := variationR_gt_one hq hq₂
  have hp : 1≤p := by change 1≤r+1; linarith only [hr]
  have hpEq : q*r=p := variationP_eq hq
  have U₀ : 0≤U s := div_nonneg (mul_nonneg ht0 (hWeights i).le) (hWeights j).le
  have V₀ : 0≤V s := div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hWeights i).le) (hWeights k).le
  have lift {f : ℝ → ℝ} {df e : ℝ} (h : HasDerivAt f df s) (he : 1≤e) :
      HasDerivAt (fun z => (f z)^e) (e*(f s)^(e-1)*df) s :=
    (Real.hasDerivAt_rpow_const (p:=e) (Or.inr he)).comp s h
  have hX := ((lift hDU hr.le).add (lift hDV hr.le)).sub_const 1
  have hMX := (hasDerivAt_moment hq (X s)).comp s hX
  have hfull := (((hβ i).add ((hβ j).mul (lift hDU hp))).add ((hβ k).mul (lift hDV hp))).sub hMX
  have power {x : ℝ} (hx : 0≤x) : x^(p-1)=x*x^(r-1) := by
    have e : p-1=(1:ℝ)+(r-1) := by change r+1-1=1+(r-1); ring
    rw [e,Real.rpow_add' hx (by linarith only [hr]),Real.rpow_one]
  convert hfull using 1 <;> first | rfl | skip
  change _ = dβ i+(dβ j*(U s)^p+β s j*(p*(U s)^(p-1)*dU))+
    (dβ k*(V s)^p+β s k*(p*(V s)^(p-1)*dV))-
    q*signedMoment q (X s)*(r*(U s)^(r-1)*dU+r*(V s)^(r-1)*dV)
  rw [power U₀,power V₀]
  change dβ i+dβ j*(U s)^p+dβ k*(V s)^p+
      p*(β s j*U s-signedMoment q (X s))*(U s)^(r-1)*dU+
      p*(β s k*V s-signedMoment q (X s))*(V s)^(r-1)*dV = _
  linear_combination -((U s)^(r-1)*dU+(V s)^(r-1)*dV)*signedMoment q (X s)*hpEq.symm

theorem hasDerivAt_variationMargin {q c1 c3 c2 : ℝ} {i j k : Fin 3}
    {u : ℝ → Fin 3 → ℝ} {du : Fin 3 → ℝ} {t : ℝ → ℝ} {dt s : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hU : ∀ i, HasDerivAt (fun t' => u t' i) (du i) s)
    (hT : HasDerivAt t dt s) (hWeights : ∀ i,0<u s i) (ht0 : 0≤t s) (ht1 : t s≤1) :
    HasDerivAt (fun z => variationMargin q c1 c3 c2 i j k (u z) (t z))
      (variationSlope q c1 c3 c2 i j k (u s) du (t s) dt) s :=
  hasDerivAt_faceMarginWith hq hq₂ hU (hasDerivAt_cubicFaceBudget hU c1 c3 c2) hT hWeights ht0 ht1


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4500000

namespace FaceIntervals

local notation "C" => CheckedInterval
local notation "c" => CheckedInterval.point

def sum (I : Fin 3 → C) : C := I 0+I 1+I 2

theorem sum_bounds {I : Fin 3 → C} {x : Fin 3 → ℝ} (h : ∀ i,(I i).Bounds (x i)) :
    (sum I).Bounds (∑ i,x i) := by
  rw [Fin.sum_univ_three]
  exact CheckedInterval.add_bounds (CheckedInterval.add_bounds (h 0) (h 1)) (h 2)

def weights (a b : C) : Fin 3 → C := ![a,b,c 1-a-b]

theorem weights_bounds {I J : C} {a b : ℝ} (ha : I.Bounds a) (hb : J.Bounds b) :
    ∀ i,(weights I J i).Bounds (faceWeights a b i) := by
  have h1 : (c 1).Bounds (1:ℝ) := by simpa using CheckedInterval.point_bounds 1
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact CheckedInterval.sub_bounds (CheckedInterval.sub_bounds h1 ha) hb

def centered (u : Fin 3 → C) (i : Fin 3) : C := c 3*u i-c 1
def variance (u : Fin 3 → C) : C := sum (fun i => (centered u i).square)
def varianceSlope (u du : Fin 3 → C) : C := c 6 * sum (fun i => centered u i*du i)

theorem centered_bounds {I : Fin 3 → C} {u : Fin 3 → ℝ} (hu : ∀ i,(I i).Bounds (u i)) (i : Fin 3) :
    (centered I i).Bounds (faceCentered u i) := by
  have h3 : (c 3).Bounds (3:ℝ) := by simpa using CheckedInterval.point_bounds 3
  have h1 : (c 1).Bounds (1:ℝ) := by simpa using CheckedInterval.point_bounds 1
  exact CheckedInterval.sub_bounds (CheckedInterval.mul_bounds h3 (hu i)) h1

theorem variance_bounds {I : Fin 3 → C} {u : Fin 3 → ℝ} (hu : ∀ i,(I i).Bounds (u i)) :
    (variance I).Bounds (faceQuadratic u) := sum_bounds fun i => CheckedInterval.square_bounds (centered_bounds hu i)

theorem varianceSlope_bounds {I J : Fin 3 → C} {u du : Fin 3 → ℝ}
    (hu : ∀ i,(I i).Bounds (u i)) (hdu : ∀ i,(J i).Bounds (du i)) :
    (varianceSlope I J).Bounds (faceQuadraticSlope u du) := by
  have h6 : (c 6).Bounds (6:ℝ) := by simpa using CheckedInterval.point_bounds 6
  exact CheckedInterval.mul_bounds h6 (sum_bounds (fun i => CheckedInterval.mul_bounds (centered_bounds hu i) (hdu i)))

def beta (c1 c3 c2 : ℚ) (u : Fin 3 → C) (i : Fin 3) : C :=
  c (1/3)+(c c1+c c3*variance u)*centered u i+c c2*((centered u i).square-variance u/c 3)

def betaSlope (c1 c3 c2 : ℚ) (u du : Fin 3 → C) (i : Fin 3) : C :=
  (c c1+c c3*variance u)*(c 3*du i)+c c3*varianceSlope u du*centered u i+
    c c2*(c 6*centered u i*du i-varianceSlope u du/c 3)

theorem beta_bounds {I : Fin 3 → C} {u : Fin 3 → ℝ} (hu : ∀ i,(I i).Bounds (u i))
    (c1 c3 c2 : ℚ) (i : Fin 3) :
    (beta c1 c3 c2 I i).Bounds (cubicFaceBudget (c1:ℝ) c3 c2 u i) := by
  have h3 : (c 3).Bounds (3:ℝ) := by simpa using CheckedInterval.point_bounds 3
  have hThird : (c (1/3)).Bounds ((1:ℝ)/3) := by simpa using CheckedInterval.point_bounds (1/3)
  have hz := centered_bounds hu i
  have hs := variance_bounds hu
  exact CheckedInterval.add_bounds (CheckedInterval.add_bounds hThird (CheckedInterval.mul_bounds (CheckedInterval.add_bounds (CheckedInterval.point_bounds c1)
    (CheckedInterval.mul_bounds (CheckedInterval.point_bounds c3) hs)) hz)) (CheckedInterval.mul_bounds (CheckedInterval.point_bounds c2)
      (CheckedInterval.sub_bounds (CheckedInterval.square_bounds hz) (CheckedInterval.div_bounds hs h3)))

theorem betaSlope_bounds {I J : Fin 3 → C} {u du : Fin 3 → ℝ}
    (hu : ∀ i,(I i).Bounds (u i)) (hdu : ∀ i,(J i).Bounds (du i)) (c1 c3 c2 : ℚ) (i : Fin 3) :
    (betaSlope c1 c3 c2 I J i).Bounds (cubicFaceSlope (c1:ℝ) c3 c2 u du i) := by
  have h3 : (c 3).Bounds (3:ℝ) := by simpa using CheckedInterval.point_bounds 3
  have h6 : (c 6).Bounds (6:ℝ) := by simpa using CheckedInterval.point_bounds 6
  have hz := centered_bounds hu i
  have hs := variance_bounds hu
  have hds := varianceSlope_bounds hu hdu
  exact CheckedInterval.add_bounds (CheckedInterval.add_bounds (CheckedInterval.mul_bounds (CheckedInterval.add_bounds (CheckedInterval.point_bounds c1)
    (CheckedInterval.mul_bounds (CheckedInterval.point_bounds c3) hs)) (CheckedInterval.mul_bounds h3 (hdu i)))
      (CheckedInterval.mul_bounds (CheckedInterval.mul_bounds (CheckedInterval.point_bounds c3) hds) hz))
    (CheckedInterval.mul_bounds (CheckedInterval.point_bounds c2)
      (CheckedInterval.sub_bounds (CheckedInterval.mul_bounds (CheckedInterval.mul_bounds h6 hz) (hdu i)) (CheckedInterval.div_bounds hds h3)))

structure Grids (n : ℕ) where
  q : ExponentGrid n
  r : ExponentGrid n
  p : ExponentGrid n
  rsub : ExponentGrid n
  qsub : ExponentGrid n
  pRange : RatInterval

structure Grids.Sound {n : ℕ} (G : Grids n) (hn : 0<n) (q : ℝ) : Prop where
  qBound : ∀ {a : C} {x : ℝ}, a.Bounds x → (CheckedInterval.power G.q hn a).Bounds (x^q)
  rBound : ∀ {a : C} {x : ℝ}, a.Bounds x → (CheckedInterval.power G.r hn a).Bounds (x^(variationR q))
  pBound : ∀ {a : C} {x : ℝ}, a.Bounds x → (CheckedInterval.power G.p hn a).Bounds (x^(variationP q))
  rsubBound : ∀ {a : C} {x : ℝ}, a.Bounds x → (CheckedInterval.power G.rsub hn a).Bounds (x^(variationR q-1))
  qsubBound : ∀ {a : C} {x : ℝ}, a.Bounds x → (CheckedInterval.signed G.qsub hn a).Bounds (signedMoment q x)
  pValue : G.pRange.Contains (variationP q)

def lowRatio (i j : Fin 3) (u : Fin 3 → C) (t : C) : C := t*u i/u j
def highRatio (i k : Fin 3) (u : Fin 3 → C) (t : C) : C := (c 1-t)*u i/u k

def marginWith {n : ℕ} (G : Grids n) (hn : 0<n) (β : Fin 3 → C) (i j k : Fin 3)
    (u : Fin 3 → C) (t : C) : C :=
  let U := lowRatio i j u t
  let V := highRatio i k u t
  let UP := CheckedInterval.power G.p hn U
  let VP := CheckedInterval.power G.p hn V
  let X := CheckedInterval.power G.r hn U+CheckedInterval.power G.r hn V-c 1
  β i+β j*UP+β k*VP-CheckedInterval.power G.q hn X.absolute

def margin {n : ℕ} (G : Grids n) (hn : 0<n) (c1 c3 c2 : ℚ) (i j k : Fin 3)
    (u : Fin 3 → C) (t : C) : C := marginWith G hn (beta c1 c3 c2 u) i j k u t

theorem marginWith_bounds {n : ℕ} {G : Grids n} {hn : 0<n} {q : ℝ} (hG : G.Sound hn q)
    (i j k : Fin 3) {I B : Fin 3 → C} {u β : Fin 3 → ℝ} {T : C} {t : ℝ}
    (hu : ∀ a,(I a).Bounds (u a)) (ht : T.Bounds t) (hβ : ∀ a,(B a).Bounds (β a)) :
    (marginWith G hn B i j k I T).Bounds (faceMarginWith q β i j k u t) := by
  have h1 : (c 1).Bounds (1:ℝ) := by simpa using CheckedInterval.point_bounds 1
  have hU := CheckedInterval.div_bounds (CheckedInterval.mul_bounds ht (hu i)) (hu j)
  have hV := CheckedInterval.div_bounds (CheckedInterval.mul_bounds (CheckedInterval.sub_bounds h1 ht) (hu i)) (hu k)
  have hX := CheckedInterval.sub_bounds (CheckedInterval.add_bounds (hG.rBound hU) (hG.rBound hV)) h1
  exact CheckedInterval.sub_bounds (CheckedInterval.add_bounds (CheckedInterval.add_bounds (hβ i)
    (CheckedInterval.mul_bounds (hβ j) (hG.pBound hU)))
      (CheckedInterval.mul_bounds (hβ k) (hG.pBound hV))) (hG.qBound (CheckedInterval.absolute_bounds hX))

theorem margin_bounds {n : ℕ} {G : Grids n} {hn : 0<n} {q : ℝ} (hG : G.Sound hn q)
    (c1 c3 c2 : ℚ) (i j k : Fin 3) {I : Fin 3 → C} {u : Fin 3 → ℝ} {T : C} {t : ℝ}
    (hu : ∀ a,(I a).Bounds (u a)) (ht : T.Bounds t) :
    (margin G hn c1 c3 c2 i j k I T).Bounds (variationMargin q c1 c3 c2 i j k u t) :=
  marginWith_bounds hG i j k hu ht (beta_bounds hu c1 c3 c2)

def slopeEvaluatorWith {n : ℕ} (G : Grids n) (hn : 0<n) (β : Fin 3 → C) (i j k : Fin 3)
    (u : Fin 3 → C) (t : C) : (Fin 3 → C) → (Fin 3 → C) → C → C :=
  let U := lowRatio i j u t
  let V := highRatio i k u t
  let X := CheckedInterval.power G.r hn U+CheckedInterval.power G.r hn V-c 1
  let φ := CheckedInterval.signed G.qsub hn X
  let P := CheckedInterval.input G.pRange
  let fU := P*(β j*U-φ)*CheckedInterval.power G.rsub hn U
  let fV := P*(β k*V-φ)*CheckedInterval.power G.rsub hn V
  let UP := CheckedInterval.power G.p hn U
  let VP := CheckedInterval.power G.p hn V
  fun dβ du dt =>
    let dU := (dt*u i+t*du i-U*du j)/u j
    let dV := ((c 0-dt)*u i+(c 1-t)*du i-V*du k)/u k
    dβ i+dβ j*UP+dβ k*VP+fU*dU+fV*dV

def slopeWith {n : ℕ} (G : Grids n) (hn : 0<n) (β dβ : Fin 3 → C) (i j k : Fin 3)
    (u du : Fin 3 → C) (t dt : C) : C := slopeEvaluatorWith G hn β i j k u t dβ du dt

def slopeEvaluator {n : ℕ} (G : Grids n) (hn : 0<n) (c1 c3 c2 : ℚ) (i j k : Fin 3)
    (u : Fin 3 → C) (t : C) : (Fin 3 → C) → C → C :=
  let calculate := slopeEvaluatorWith G hn (beta c1 c3 c2 u) i j k u t
  fun du dt => calculate (betaSlope c1 c3 c2 u du) du dt

def slope {n : ℕ} (G : Grids n) (hn : 0<n) (c1 c3 c2 : ℚ) (i j k : Fin 3)
    (u du : Fin 3 → C) (t dt : C) : C :=
  slopeEvaluator G hn c1 c3 c2 i j k u t du dt

theorem slopeWith_bounds {n : ℕ} {G : Grids n} {hn : 0<n} {q : ℝ} (hG : G.Sound hn q)
    (i j k : Fin 3) {I J B dB : Fin 3 → C} {u du β dβ : Fin 3 → ℝ}
    {T D : C} {t dt : ℝ} (hu : ∀ a,(I a).Bounds (u a)) (hdu : ∀ a,(J a).Bounds (du a))
    (ht : T.Bounds t) (hdt : D.Bounds dt) (hβ : ∀ a,(B a).Bounds (β a))
    (hdβ : ∀ a,(dB a).Bounds (dβ a)) :
    (slopeWith G hn B dB i j k I J T D).Bounds (faceSlopeWith q β dβ i j k u du t dt) := by
  have h1 : (c 1).Bounds (1:ℝ) := by simpa using CheckedInterval.point_bounds 1
  have h0 : (c 0).Bounds (0:ℝ) := by simpa using CheckedInterval.point_bounds 0
  have hU := CheckedInterval.div_bounds (CheckedInterval.mul_bounds ht (hu i)) (hu j)
  have hTm := CheckedInterval.sub_bounds h1 ht
  have hV := CheckedInterval.div_bounds (CheckedInterval.mul_bounds hTm (hu i)) (hu k)
  have hX := CheckedInterval.sub_bounds (CheckedInterval.add_bounds (hG.rBound hU) (hG.rBound hV)) h1
  have hφ := hG.qsubBound hX
  have hP := CheckedInterval.input_bounds hG.pValue
  have hfU := CheckedInterval.mul_bounds (CheckedInterval.mul_bounds hP (CheckedInterval.sub_bounds
    (CheckedInterval.mul_bounds (hβ j) hU) hφ)) (hG.rsubBound hU)
  have hfV := CheckedInterval.mul_bounds (CheckedInterval.mul_bounds hP (CheckedInterval.sub_bounds
    (CheckedInterval.mul_bounds (hβ k) hV) hφ)) (hG.rsubBound hV)
  have hdU := CheckedInterval.div_bounds (CheckedInterval.sub_bounds (CheckedInterval.add_bounds (CheckedInterval.mul_bounds hdt (hu i))
    (CheckedInterval.mul_bounds ht (hdu i))) (CheckedInterval.mul_bounds hU (hdu j))) (hu j)
  have hdV := CheckedInterval.div_bounds (CheckedInterval.sub_bounds (CheckedInterval.add_bounds (CheckedInterval.mul_bounds (CheckedInterval.sub_bounds h0 hdt) (hu i))
    (CheckedInterval.mul_bounds hTm (hdu i))) (CheckedInterval.mul_bounds hV (hdu k))) (hu k)
  simp only [zero_sub] at hdV
  exact CheckedInterval.add_bounds (CheckedInterval.add_bounds (CheckedInterval.add_bounds (CheckedInterval.add_bounds (hdβ i) (CheckedInterval.mul_bounds (hdβ j) (hG.pBound hU)))
    (CheckedInterval.mul_bounds (hdβ k) (hG.pBound hV))) (CheckedInterval.mul_bounds hfU hdU)) (CheckedInterval.mul_bounds hfV hdV)

theorem slope_bounds {n : ℕ} {G : Grids n} {hn : 0<n} {q : ℝ} (hG : G.Sound hn q)
    (c1 c3 c2 : ℚ) (i j k : Fin 3) {I J : Fin 3 → C} {u du : Fin 3 → ℝ}
    {T D : C} {t dt : ℝ} (hu : ∀ a,(I a).Bounds (u a)) (hdu : ∀ a,(J a).Bounds (du a))
    (ht : T.Bounds t) (hdt : D.Bounds dt) :
    (slope G hn c1 c3 c2 i j k I J T D).Bounds (variationSlope q c1 c3 c2 i j k u du t dt) :=
  slopeWith_bounds hG i j k hu hdu ht hdt (beta_bounds hu c1 c3 c2) (betaSlope_bounds hu hdu c1 c3 c2)

end FaceIntervals

end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem variationSlope_linear {q c1 c3 c2 : ℝ} {i j k : Fin 3} (u : Fin 3 → ℝ)
    (t da db dt : ℝ) :
    variationSlope q c1 c3 c2 i j k u (faceDirection da db) t dt =
    da*variationSlope q c1 c3 c2 i j k u (faceDirection 1 0) t 0+
    db*variationSlope q c1 c3 c2 i j k u (faceDirection 0 1) t 0+
    dt*variationSlope q c1 c3 c2 i j k u (faceDirection 0 0) t 1 := by
  have h (l : Fin 3) : faceDirection da db l=da*faceDirection 1 0 l+db*faceDirection 0 1 l := by
    fin_cases l <;> simp [faceDirection,Matrix.cons_val_two] <;> ring
  have hz (l : Fin 3) : faceDirection 0 0 l=0 := by
    fin_cases l <;> norm_num [faceDirection,Matrix.cons_val_two]
  simp only [variationSlope,cubicFaceSlope,firstVariationU_slope,firstVariationV_slope,faceQuadraticSlope,
    Fin.sum_univ_three,div_eq_mul_inv]
  simp_rw [h,hz]
  ring

def faceBoxMidpoint (r : RatInterval) : ℚ := (r.lo+r.hi)/2

abbrev FaceBox := Fin 3 → RatInterval

def FaceBox.Contains (b : FaceBox) (v : Fin 3 → ℝ) : Prop := ∀ i,(b i).Contains (v i)

def FaceBox.split (b : FaceBox) (i : Fin 3) (right : Bool) : FaceBox :=
  Function.update b i (if right then ⟨faceBoxMidpoint (b i),(b i).hi⟩ else ⟨(b i).lo,faceBoxMidpoint (b i)⟩)

theorem FaceBox.split_covers {b : FaceBox} {v : Fin 3 → ℝ} (hv : b.Contains v) (i : Fin 3) :
    ∃ side, (b.split i side).Contains v := by
  rcases le_total (v i) (faceBoxMidpoint (b i):ℝ) with h | h
  · refine ⟨false,fun j => ?_⟩
    by_cases he : j=i
    · subst j
      simpa [FaceBox.split,RatInterval.Contains] using (show ((b i).lo:ℝ)≤v i ∧ v i≤(faceBoxMidpoint (b i):ℝ) from ⟨(hv i).1,h⟩)
    · simpa [FaceBox.split,Function.update_of_ne he] using hv j
  · refine ⟨true,fun j => ?_⟩
    by_cases he : j=i
    · subst j
      simpa [FaceBox.split,RatInterval.Contains] using (show (faceBoxMidpoint (b i):ℝ)≤v i ∧ v i≤((b i).hi:ℝ) from ⟨h,(hv i).2⟩)
    · simpa [FaceBox.split,Function.update_of_ne he] using hv j

def FaceBox.IsPositive (b : FaceBox) : Prop :=
  0<(b 0).lo ∧ 0<(b 1).lo ∧ (b 0).hi+(b 1).hi<1 ∧ 0≤(b 2).lo ∧ (b 2).hi≤1

instance (b : FaceBox) : Decidable b.IsPositive := by unfold FaceBox.IsPositive; infer_instance

def FaceBox.Outside (b : FaceBox) (minWeight maxWeight : ℚ) : Prop :=
  (b 0).hi<(b 1).lo ∨ (b 1).hi<1-(b 0).hi-(b 1).hi ∨
  1-(b 0).lo-(b 1).lo<minWeight ∨ maxWeight<(b 0).lo

instance (b : FaceBox) (a z : ℚ) : Decidable (b.Outside a z) := by unfold FaceBox.Outside; infer_instance

theorem FaceBox.outside_not_needed {b : FaceBox} {v : Fin 3 → ℝ} {low high : ℚ}
    (h : b.Outside low high) (hv : b.Contains v)
    (h01 : v 1≤v 0) (h12 : 1-v 0-v 1≤v 1) (hmin : (low:ℝ)≤1-v 0-v 1) (hmax : v 0≤(high:ℝ)) : False := by
  rcases h with h | h | h | h
  · have hh : ((b 0).hi:ℝ)<(b 1).lo := by exact_mod_cast h
    linarith only [hh,(hv 0).2,(hv 1).1,h01]
  · have hh : ((b 1).hi:ℝ)<1-(b 0).hi-(b 1).hi := by exact_mod_cast h
    linarith only [hh,(hv 0).2,(hv 1).2,h12]
  · have hh : 1-((b 0).lo:ℝ)-(b 1).lo<low := by exact_mod_cast h
    linarith only [hh,(hv 0).1,(hv 1).1,hmin]
  · have hh : (high:ℝ)<(b 0).lo := by exact_mod_cast h
    linarith only [hh,(hv 0).1,hmax]

structure FaceConfig (n : ℕ) where
  grids : FaceIntervals.Grids n
  hn : 0<n
  c1 : ℚ
  c3 : ℚ
  c2 : ℚ
  i : Fin 3
  j : Fin 3
  k : Fin 3

namespace FaceConfig

def numericalMargin {n : ℕ} (G : FaceConfig n) (b : FaceBox) (center : Bool) : CheckedInterval :=
  let sample := fun j => if center then CheckedInterval.point (faceBoxMidpoint (b j)) else CheckedInterval.input (b j)
  let I := FaceIntervals.weights (sample 0) (sample 1)
  FaceIntervals.margin G.grids G.hn G.c1 G.c3 G.c2 G.i G.j G.k I (sample 2)

noncomputable def realMargin {n : ℕ} (G : FaceConfig n) (q : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  variationMargin q G.c1 G.c3 G.c2 G.i G.j G.k (faceWeights (v 0) (v 1)) (v 2)

private def direction (d : Fin 3) : Fin 3 → CheckedInterval :=
  let a : ℚ := if d=0 then 1 else 0
  let b : ℚ := if d=1 then 1 else 0
  fun i => CheckedInterval.point (![a,b,-a-b] i)

private def directionT (d : Fin 3) : CheckedInterval := CheckedInterval.point (if d=2 then 1 else 0)

def numericalSlopes {n : ℕ} (G : FaceConfig n) (b : FaceBox) : Fin 3 → CheckedInterval :=
  let I := FaceIntervals.weights (CheckedInterval.input (b 0)) (CheckedInterval.input (b 1))
  let calculate := FaceIntervals.slopeEvaluator G.grids G.hn G.c1 G.c3 G.c2 G.i G.j G.k I
    (CheckedInterval.input (b 2))
  fun d => calculate (direction d) (directionT d)

def numericalSlope {n : ℕ} (G : FaceConfig n) (b : FaceBox) (d : Fin 3) : CheckedInterval :=
  G.numericalSlopes b d

noncomputable def realSlope {n : ℕ} (G : FaceConfig n) (q : ℝ) (v : Fin 3 → ℝ) (d : Fin 3) : ℝ :=
  variationSlope q G.c1 G.c3 G.c2 G.i G.j G.k (faceWeights (v 0) (v 1))
    (faceDirection (if d=0 then 1 else 0) (if d=1 then 1 else 0)) (v 2) (if d=2 then 1 else 0)

def cost {n : ℕ} (G : FaceConfig n) (b : FaceBox) (d : Fin 3) : ℚ :=
  (b d).radius*(G.numericalSlope b d).range.absUpper

def Direct {n : ℕ} (G : FaceConfig n) (b : FaceBox) : Prop :=
  (G.numericalMargin b false).ok=true ∧ 0<(G.numericalMargin b false).range.lo

def Taylor {n : ℕ} (G : FaceConfig n) (b : FaceBox) : Prop :=
  b.IsPositive ∧ (G.numericalMargin b true).ok=true ∧
    (∀ i,(G.numericalSlope b i).ok=true) ∧
    G.cost b 0+G.cost b 1+G.cost b 2<(G.numericalMargin b true).range.lo

instance {n : ℕ} (G : FaceConfig n) (b : FaceBox) : Decidable (G.Direct b) := by unfold Direct; infer_instance
instance {n : ℕ} (G : FaceConfig n) (b : FaceBox) : Decidable (G.Taylor b) := by unfold Taylor; infer_instance

theorem direct_positive {n : ℕ} {G : FaceConfig n} {q : ℝ} (hg : G.grids.Sound G.hn q)
    {b : FaceBox} {v : Fin 3 → ℝ} (hb : G.Direct b) (hv : b.Contains v) : 0<G.realMargin q v := by
  have he := FaceIntervals.margin_bounds (G:=G.grids) hg G.c1 G.c3 G.c2 G.i G.j G.k
    (FaceIntervals.weights_bounds (CheckedInterval.input_bounds (hv 0)) (CheckedInterval.input_bounds (hv 1)))
    (CheckedInterval.input_bounds (hv 2))
  exact (show (0:ℝ)<(G.numericalMargin b false).range.lo by exact_mod_cast hb.2).trans_le (he hb.1).1

private theorem midpoint_margin {n : ℕ} {G : FaceConfig n} {q : ℝ} (hg : G.grids.Sound G.hn q) (b : FaceBox) :
    (G.numericalMargin b true).Bounds (G.realMargin q (fun i => (faceBoxMidpoint (b i):ℝ))) :=
  FaceIntervals.margin_bounds hg G.c1 G.c3 G.c2 G.i G.j G.k
    (FaceIntervals.weights_bounds (CheckedInterval.point_bounds (faceBoxMidpoint (b 0)))
      (CheckedInterval.point_bounds (faceBoxMidpoint (b 1))))
    (CheckedInterval.point_bounds (faceBoxMidpoint (b 2)))

private theorem numericalSlope_bounds {n : ℕ} {G : FaceConfig n} {q : ℝ} (hg : G.grids.Sound G.hn q)
    {b : FaceBox} {v : Fin 3 → ℝ} (hv : b.Contains v) (d : Fin 3) :
    (G.numericalSlope b d).Bounds (G.realSlope q v d) := by
  have hdir (i : Fin 3) : (direction d i).Bounds
      (faceDirection (if d=0 then 1 else 0) (if d=1 then 1 else 0) i) := by
    have h₀ : (CheckedInterval.point 0).Bounds 0 := by simpa using CheckedInterval.point_bounds 0
    have h₁ : (CheckedInterval.point 1).Bounds 1 := by simpa using CheckedInterval.point_bounds 1
    have hneg : (CheckedInterval.point (-1)).Bounds (-1) := by simpa using CheckedInterval.point_bounds (-1)
    fin_cases d <;> fin_cases i <;> norm_num [direction,faceDirection,Matrix.cons_val_two]
    all_goals first | exact h₀ | exact h₁ | exact hneg
  have hT : (directionT d).Bounds (if d=2 then 1 else (0:ℝ)) := by
    unfold directionT
    split_ifs <;> first | simpa using CheckedInterval.point_bounds 1 | simpa using CheckedInterval.point_bounds 0
  exact FaceIntervals.slope_bounds hg G.c1 G.c3 G.c2 G.i G.j G.k
    (FaceIntervals.weights_bounds (CheckedInterval.input_bounds (hv 0)) (CheckedInterval.input_bounds (hv 1)))
    hdir (CheckedInterval.input_bounds (hv 2)) hT

theorem taylor_positive {n : ℕ} {G : FaceConfig n} {q : ℝ} (hg : G.grids.Sound G.hn q)
    (hq : 1<q) (hq₂ : q<2) {b : FaceBox} {v : Fin 3 → ℝ} (hb : G.Taylor b) (hv : b.Contains v) :
    0<G.realMargin q v := by
  let m (i : Fin 3) : ℝ := (faceBoxMidpoint (b i):ℝ)
  let d (i : Fin 3) := v i-m i
  let path (s : ℝ) (i : Fin 3) := m i+s*d i
  let E : ℝ := (G.cost b 0:ℝ)+(G.cost b 1:ℝ)+(G.cost b 2:ℝ)
  let F (s : ℝ) := G.realMargin q (path s)+E*s
  have hPath (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : b.Contains (path s) := by
    intro i
    have hi := hv i
    have hm₀ : ((b i).lo:ℝ)≤m i := by
      dsimp [m,faceBoxMidpoint]
      push_cast
      linarith only [hi.1,hi.2]
    have hm₁ : m i≤((b i).hi:ℝ) := by
      dsimp [m,faceBoxMidpoint]
      push_cast
      linarith only [hi.1,hi.2]
    change ((b i).lo:ℝ)≤path s i ∧ path s i≤((b i).hi:ℝ)
    rw [show path s i=(1-s)*m i+s*v i by dsimp [path,d]; ring]
    constructor
    · have H := mul_le_mul_of_nonneg_left hm₀ (sub_nonneg.mpr hs.2)
      have J := mul_le_mul_of_nonneg_left hi.1 hs.1
      linarith only [H,J]
    · have H := mul_le_mul_of_nonneg_left hm₁ (sub_nonneg.mpr hs.2)
      have J := mul_le_mul_of_nonneg_left hi.2 hs.1
      linarith only [H,J]
  have hRadius (i : Fin 3) : |d i|≤((b i).radius:ℝ) := by
    change |v i-(faceBoxMidpoint (b i):ℝ)|≤((b i).radius:ℝ)
    rw [abs_le,RatInterval.radius,faceBoxMidpoint]
    push_cast
    exact ⟨by linarith only [(hv i).1],by linarith only [(hv i).2]⟩
  have hD (s : ℝ) (i : Fin 3) : HasDerivAt (fun t => path t i) (d i) s := by
    simpa only [path,id_eq,one_mul] using (((hasDerivAt_id s).mul_const (d i)).const_add (m i))
  have hWt (s : ℝ) (i : Fin 3) :
      HasDerivAt (fun t => faceWeights (path t 0) (path t 1) i) (faceDirection (d 0) (d 1) i) s := by
    fin_cases i
    · exact hD s 0
    · exact hD s 1
    · have hh := (hasDerivAt_const s (1:ℝ)).sub (hD s 0) |>.sub (hD s 1)
      convert hh using 1 <;> first | rfl | simp [faceDirection,Matrix.cons_val_two]
  have hDF (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivAt F (d 0*G.realSlope q (path s) 0+d 1*G.realSlope q (path s) 1+
        d 2*G.realSlope q (path s) 2+E) s := by
    have hb0 : (0:ℝ)<(b 0).lo := by exact_mod_cast hb.1.1
    have hb1 : (0:ℝ)<(b 1).lo := by exact_mod_cast hb.1.2.1
    have hb2 : ((b 0).hi:ℝ)+(b 1).hi<1 := by exact_mod_cast hb.1.2.2.1
    have ht0 : 0≤path s 2 := (show (0:ℝ)≤(b 2).lo by exact_mod_cast hb.1.2.2.2.1).trans (hPath s hs 2).1
    have ht1 : path s 2≤1 := (hPath s hs 2).2.trans (by exact_mod_cast hb.1.2.2.2.2)
    have hW : ∀ i,0<faceWeights (path s 0) (path s 1) i := by
      intro i
      fin_cases i
      · exact hb0.trans_le (hPath s hs 0).1
      · exact hb1.trans_le (hPath s hs 1).1
      · change 0<1-path s 0-path s 1
        linarith only [hb2,(hPath s hs 0).2,(hPath s hs 1).2]
    have hd := hasDerivAt_variationMargin (c1:=(G.c1:ℝ)) (c3:=G.c3) (c2:=G.c2) (i:=G.i) (j:=G.j) (k:=G.k)
      hq hq₂ (hWt s) (hD s 2) hW ht0 ht1
    rw [variationSlope_linear] at hd
    have H := hd.add ((hasDerivAt_id s).const_mul E)
    convert H using 1 <;> first | rfl | simp [realSlope,id_eq]
  have hCosts (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (i : Fin 3) :
      |d i*G.realSlope q (path s) i|≤(G.cost b i:ℝ) := by
    have hslope := RatInterval.abs_le_upper (numericalSlope_bounds hg (hPath s hs) i (hb.2.2.1 i))
    rw [abs_mul]
    unfold cost
    push_cast
    exact mul_le_mul (hRadius i) hslope (abs_nonneg _) ((abs_nonneg _).trans (hRadius i))
  have hM : MonotoneOn F (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hDF s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hDF s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs' : s∈Icc (0:ℝ) 1 := interior_subset hs
    rw [(hDF s hs').deriv]
    have ha := (abs_le.mp (hCosts s hs' 0)).1
    have hb := (abs_le.mp (hCosts s hs' 1)).1
    have hc := (abs_le.mp (hCosts s hs' 2)).1
    dsimp [E]
    linarith only [ha,hb,hc]
  have h₀ : path 0=m := by funext i; simp [path]
  have h₁ : path 1=v := by funext i; simp [path,d]
  have H := hM (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num) (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num) zero_le_one
  change G.realMargin q (path 0)+E*0≤G.realMargin q (path 1)+E*1 at H
  rw [h₀,h₁,mul_zero,add_zero,mul_one] at H
  have hmid := (midpoint_margin hg b hb.2.1).1
  have hT : E<((G.numericalMargin b true).range.lo:ℝ) := by dsimp [E]; exact_mod_cast hb.2.2.2
  change ((G.numericalMargin b true).range.lo:ℝ)≤G.realMargin q m at hmid
  linarith only [hT,hmid,H]

end FaceConfig

inductive FaceTree where
  | skip | direct | taylor
  | split (axis : Fin 3) (lower upper : FaceTree)

def FaceTree.Valid {n : ℕ} (cfg : FaceConfig n) (low high : ℚ) (box : FaceBox) : FaceTree → Prop
  | .skip => box.Outside low high
  | .direct => cfg.Direct box
  | .taylor => cfg.Taylor box
  | .split i x y => x.Valid cfg low high (box.split i false) ∧ y.Valid cfg low high (box.split i true)

instance FaceTree.validDecidable {n : ℕ} (cfg : FaceConfig n) (low high : ℚ) (box : FaceBox) (T : FaceTree) :
    Decidable (T.Valid cfg low high box) :=
  match T with
  | .skip => inferInstanceAs (Decidable (box.Outside low high))
  | .direct => inferInstanceAs (Decidable (cfg.Direct box))
  | .taylor => inferInstanceAs (Decidable (cfg.Taylor box))
  | .split i x y =>
    @instDecidableAnd _ _ (FaceTree.validDecidable cfg low high (box.split i false) x)
      (FaceTree.validDecidable cfg low high (box.split i true) y)

theorem FaceTree.sound {n : ℕ} {cfg : FaceConfig n} {q : ℝ} (hG : cfg.grids.Sound cfg.hn q)
    (hq : 1<q) (hq₂ : q<2) {lo hi : ℚ} {b : FaceBox} {T : FaceTree} (h : T.Valid cfg lo hi b)
    {v : Fin 3 → ℝ} (hv : b.Contains v) (h01 : v 1≤v 0) (h12 : 1-v 0-v 1≤v 1)
    (hlo : (lo:ℝ)≤1-v 0-v 1) (hhi : v 0≤(hi:ℝ)) : 0<cfg.realMargin q v := by
  induction T generalizing b with
  | skip => exact (FaceBox.outside_not_needed h hv h01 h12 hlo hhi).elim
  | direct => exact FaceConfig.direct_positive hG h hv
  | taylor => exact FaceConfig.taylor_positive hG hq hq₂ h hv
  | split i x y I J =>
    obtain ⟨side,hs⟩ := FaceBox.split_covers hv i
    cases side
    · exact I h.1 hs
    · exact J h.2 hs


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

namespace FaceIntervals

def qLower : ℚ := 780239/492276
def qUpper : ℚ := 301994/190537
def rLower : ℚ := 1/(qUpper-1)
def rUpper : ℚ := 1/(qLower-1)

structure Grids.ValidCritical {n : ℕ} (G : Grids n) : Prop where
  q : G.q.Valid qLower qUpper
  r : G.r.Valid rLower rUpper
  p : G.p.Valid (rLower+1) (rUpper+1)
  rsub : G.rsub.Valid (rLower-1) (rUpper-1)
  qsub : G.qsub.Valid (qLower-1) (qUpper-1)
  pRange : G.pRange=⟨rLower+1,rUpper+1⟩

private theorem q_bounds : (qLower:ℝ)≤criticalQ ∧ criticalQ≤(qUpper:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem r_bounds : (rLower:ℝ)≤variationR criticalQ ∧
    variationR criticalQ≤(rUpper:ℝ) := by
  have hL : (0:ℝ)<(qLower:ℝ)-1 := by norm_num [qLower]
  have hQ : 0<criticalQ-1 := hL.trans_le (sub_le_sub_right q_bounds.1 1)
  unfold rLower rUpper variationR
  push_cast
  exact ⟨one_div_le_one_div_of_le hQ (sub_le_sub_right q_bounds.2 1),
    one_div_le_one_div_of_le hL (sub_le_sub_right q_bounds.1 1)⟩

theorem Grids.ValidCritical.sound {n : ℕ} {G : Grids n} (hG : G.ValidCritical)
    (hn : 0<n) : G.Sound hn criticalQ := by
  obtain ⟨hql,hqh⟩ := q_bounds
  obtain ⟨hrl,hrh⟩ := r_bounds
  have hq₁ : 1≤criticalQ := (show (1:ℝ)≤qLower by norm_num [qLower]).trans hql
  have hq₂ : criticalQ≤3 := hqh.trans (by norm_num [qUpper])
  have hr₂ : variationR criticalQ≤2 := hrh.trans (by norm_num [rUpper,qLower])
  have lp : ((rLower+1:ℚ):ℝ)≤variationP criticalQ := by
    simpa only [Rat.cast_add,Rat.cast_one,variationP] using add_le_add_left hrl 1
  have up : variationP criticalQ≤((rUpper+1:ℚ):ℝ) := by
    simpa only [Rat.cast_add,Rat.cast_one,variationP] using add_le_add_left hrh 1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a x h
    exact CheckedInterval.power_bounds hn hG.q (by norm_num [qLower]) hql hqh hq₂ h
  · intro a x h
    exact CheckedInterval.power_bounds hn hG.r (by norm_num [rLower,qUpper]) hrl hrh (by linarith only [hr₂]) h
  · intro a x h
    exact CheckedInterval.power_bounds hn hG.p (by norm_num [rLower,qUpper]) lp up (by unfold variationP; linarith only [hr₂]) h
  · intro a x h
    exact CheckedInterval.power_bounds hn hG.rsub (by norm_num [rLower,qUpper])
      (by simpa only [Rat.cast_sub,Rat.cast_one] using sub_le_sub_right hrl 1)
      (by simpa only [Rat.cast_sub,Rat.cast_one] using sub_le_sub_right hrh 1) (by linarith only [hr₂]) h
  · intro a x h
    exact CheckedInterval.signed_bounds hn hG.qsub (by norm_num [qLower])
      (by simpa only [Rat.cast_sub,Rat.cast_one] using sub_le_sub_right hql 1)
      (by simpa only [Rat.cast_sub,Rat.cast_one] using sub_le_sub_right hqh 1) (by linarith only [hq₂]) hq₁ h
  · rw [hG.pRange]
    exact ⟨lp,up⟩

end FaceIntervals


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

open FaceIntervals

set_option maxRecDepth 15000

set_option maxHeartbeats 15000000

private def gridData_q (i : ℕ) : ℕ × ℕ :=
  let record := (976919035157719239066990349381782139797283195747446081085402231988048477347679160344471093188834483229009648151810706435340604274296025607671622885245245742952113433896874460226332328496115351498839458741860634362187408887129836023831489634906811245935731826442590569154863007486808354302450673279352076540231795673441008086189204591870229800713009130695866746832710703076115465158863194368596095665586268118875246671903102755687917895491811204230088816457587256417104875529415424612045198561065018593711446636323750187910665801207341112817686661900198250024675442343124319712490820034060666110084901636726171823755929342082049689908127220312702678912842811092985275276810606369251810302601595172479430027776946755714867627433349087789263058776856076393955147606533809801346389909513543608000056669604719907702807578170959616398628278568758974424169316055637140569951447379274290478054265495552:ℕ) / 2^(90*i)
  (record%35184372088832,record/35184372088832%35184372088832)

private def gridScales_q (i : ℕ) : ℕ × ℕ :=
  let record := (153536021890795009228498302400775951553147754282201986509491022244387805803761236379188925246865724533714877734517557603135110428048627280679840104600450296044796768153168962073591489485077404916424123508844319860297170597279063734769504681517778781628350572065382793918784506957019144511206604733300378382687028534119362727983191467505584202390215436770511374366233972136161850870816862302954145609259903378168603135762027575375933255005508419307955102058263577166198863349542201456381823171019589277727729159960583928325696549604875916910994814339558119601722901732657222260664660531073833423827086059797543389197786949935973795370824144553202055524373072906158484476480731777288879216397832211221527845353489282795641645026360276623110029924378098171369600656625426098616715804420915810028178718322177346027091848313145196166028999861061793587550273963098861213105036475424314277569565745543526886415471425395700549530191068680178881290929467139583727994480123938005217563139892681555262939889440848924913881619028752608504776539435771864769947088891579538245919118726141444962546116073778662842036460427855708910386659284667552993356577247770763815311583671521530543458858806391347155069638422069791297108673901855285621174116751912830631391404240130388746638644017277100853381832944765304300351345774938281749066737807091162472678015078179340822881261712769347324202490556351114722740717141552303278593855584037644642439424514917761786924144927871750838407292241910765783604004314333373931633383511925446543917017642392293248843859787473067692675434344809107676254759959979186215397556855575426132448102512323884578755090238004703612174045651580913279920789412444015177862329842922409467159556378995169097990851579167229504170682166894395019472084723895143927814296251198288275449550468716268002067368239489079341073382289878478016473695095442986981077457908295378223285116656778890349444228763337311302655110424836559756170070277132132323100507428360661890323067389778283144209186042752030198663473129708485059900606960387827020572121076578094839086441467986647714311547619900754891639672920100345418145438125957392670027797053543653461279340216261727243497274153018808896859122161930872874137650660441108402378667018392034593424343768011940203528471711582548372912361523436313084503372886499543691397071491215687695267968504759520351499988498421613528977514734697095703541437561520383636266294458285549759757909270111808140721223886249672677935522130929734331445769397810195320444585779511926302497966162997493567178501219403759654011951061782661958036407000095455073670090124765844767546390833481599099807983688175621812988667827987826404792961564076506024282054571662068243050430939870731708177993647922231940560327608201941251516490120101785051225168279567604044562648006656:ℕ) / 2^(138*i)
  (record%590295810358705651712,record/590295810358705651712%590295810358705651712)

def faceGrid_q : ExponentGrid 32 := ⟨⟨fun i => gridData_q i.val⟩,fun i => gridScales_q i.val⟩

theorem faceGrid_q_valid : faceGrid_q.Valid qLower qUpper := by decide +kernel

private def gridData_r (i : ℕ) : ℕ × ℕ :=
  let record := (1065004624965005907834350176827577511256022714131019183915785278267361798146111846993925346842991531153113943125241209775569395705112741736197411625025830764706098275389289867240875611810394775166940498385810261140609098059081240188434748770294994820552040046706053268070496507816681245662409960681449891930852808400372575182255397087107096788735641223746941746370391687793162376941991499830636913209499421040252946753595746981106534410315843899506200182617284828032247573260352458407148451469884109305140715594119249912387547678988154137608547534653192083222552671685081854682756068480025496020911273266059595740715790924664784683516878775789000242685809272549037186887354191997945349698372574330138460765688284579442497139496898867322104228166161305683368261343618681203171289115607797384043462419291906121238253937802951952175625130225268516922196923667544501313443691825628711510939194793984:ℕ) / 2^(90*i)
  (record%35184372088832,record/35184372088832%35184372088832)

private def gridScales_r (i : ℕ) : ℕ × ℕ :=
  let record := (72456254651037419024106067740609564393927430775755336990942361256755274382995124562460348542070412988449475427449333450456461102176024567050068275166582974560623178252608687008567406940240499653115888131449041333820932323048687303362986625814447318713821577350986005303090736026357640075040458708066198639996916195467746658945905204921144197403808060954958208420877621375624668875234177282800016942460473890171374663223249358148963499335455364217036750041250291791586634124375938299580848118510729162431067808616618158182986236752690554225080466676605690756462000708624343506069055541607982642646032998816310636336541685492729119696101510124947660036404025200918737094615984548362754202541277472835715349210966220429089842511841527340415278351683911906548039161010698806094369457908013789691701890590120422468589888316921356780514164717344551490402329491989885740924971056929683257165015728054615823368321457836598336570432822545701530893860619494237681410214521047328766292836845125556490871625054930021304848830503842484265584375457375835402505501135555034802314981339961400274112544035202321595025863976618687130720667725887548534458486965217048476748240566562905466463502289724858959688943226256169909187733414880134608155132444735539618549617971840661456907781265891407888751213854408244988056181940241081287789976334882590197116524750850851218634702919387268738343099077344355910738540602299322358326535758138966306691551161782655667877826093038723049990844867538661053340525755289551164342445641230730262466553311372756251397839870108950962012695917365770176733949093591138985947540250981759351705642511049163206888071655201045502219528999784080058812454697193261208056103247244109666695128808836750400569687070571721376020583628225041282358801632450740411480715975271584287915136184745846863489796476341758982814090779119432666758623096522723808995207021131069997407764059843006646610459978280036502028063079773437163707609135357289649849955624811309404751761150199255397192450359000192033754277296029127130463627723835437434792807412419688540971681280591333351271485656129170390251220323341013815962149095659894589401183177965274903760526127548903089623905140398020626366676221666775320806845236602792651780558093615003533800625849935225223003842454597895704252106954697790804678531602449378695283229039344655646031162780758122226056098512910688118693081139846532628704161973760602627677957090632898195548892790304853657177315429445981920278242023535604852768395379613226017625272491514217217578877281311144433342979973958702654884522219069130475378307556466618643116765205513845895043099991717467201460406963709305490212402142660496368474063795239820710737920401060590896585332670201711546191716517360590405263522901761980593210051766966472071455628361379530177623162272437814980179146660188941163922095499188359634519324049241136283229953688949558870016:ℕ) / 2^(142*i)
  (record%2361183241434822606848,record/2361183241434822606848%2361183241434822606848)

def faceGrid_r : ExponentGrid 32 := ⟨⟨fun i => gridData_r i.val⟩,fun i => gridScales_r i.val⟩

theorem faceGrid_r_valid : faceGrid_r.Valid rLower rUpper := by decide +kernel

private def gridData_p (i : ℕ) : ℕ × ℕ :=
  let record := (78583471016183627125127620558856205682511357491763875258223025803933332184712537341564078117449498487149154694610482729945423829105477507788482142921437731094126643843202815772429860230051066244102031139039033049883039504126361656129009955453969821474290785366000081426522551837303294970622197112410301054196587491972014333085370623572418514192393494253197550271798242280046174281862841534218097259709682285451060286029168430097417365733557817914932193030415092987496248691405789306388914371376806193680239512574502476934106761971586002500611435486337425849174436460205544677764201667628745178508859399902266303006342584039792891026079679523639622206941276113702733979862594457798378355849045678536249990762140719892244185385222422565995052638800301996188594812204550990352471952400112502999536043230498733209351088055827986356517659150688286229460457108684444203005187735027479107915717989620354568026356289019904:ℕ) / 2^(92*i)
  (record%70368744177664,record/70368744177664%70368744177664)

private def gridScales_p (i : ℕ) : ℕ × ℕ :=
  let record := (185518226816393346722064181806710514877196479611722095842144045961618027052396946610068679982792303274218395030112220794653129772913329480113239088661558149603591323751635290876411455282648983858673519203301672227526253958042176781814967148961562159786527987810738359835722081660233091603478086177857737973045441108733289741852256281764085748712260235401253131784730377345448888458613665821682832114041711765901547415337392963503688725811188658976368249495478994609692775536213643332990630097048957769335689507927913978747105189055559430356222731912390535466987979095074203698696313876615137380296525863967415718747892652084719360106824311648313390652039746514492385644008069675305998932854066411319188375213453148824111602932503257794278037152939142333106774473736941200912227605922071100643256908352576399677334352158068560274528919614723562041289389218442428106257813196894673718950606335042389431942678115825882394811621673529331017735953309064973309542423517322794497579710738616951350658123436047363679047359061523137655134573806057186573909268179308743846625324029080177018314212832686598463782355350631229098236366694158769418183360165973428573007849478786882507307851474512431144141827119907385958263322257349442799242707151896372024250639102752833154932807279619275089699996268982133561851811295041562585123621891731554612311789449487013617428864434497393074857218272885230617098723303566638915456266950141996773343748889180442140675557825372017907696392420314936457393071272157027562366301977649580930056252340832992054166235513531763830970251936930213111129025877106283417052317454694973376737977146626773339661929405379251328930249244284968014427343051190216487697959248213022382297615003937886820796715852880839865625497668905030943892305235374452466569489778440537962655282154681496416280951475810261392267526763704296221696918610300787620217907342403355277523825143713462448972493486637647380842897868473794094824467453549346932412628807905860177833043476057024557473362511575646704718128321504664759306633011538272450767576224767027934419829096008639459231796896229328080776800615887620549052877529201639481833527231728652730933321061033183129026422467431031175842605689506626974341583391582613127055026524337503105213668066470473578267740229821135872411766687986616380325877092268779504828568088006584824937628980524311183277203843419268970090331049412997662809202341971971920607655551653400502265238083193462813302203841315066892501235409005751772906482989165701510350663453999742144567419618347618620652015488120501497869410801962235025127174696695925723449211518585805798580917243869209745847185996734931879193103085159468870882683746800559947016105819402227336928172174455036111883093181175096965368536471671861728593057049382645493982233109140486927114011852456967592531303460912830711891887325712635437798726306573256860133269597660270751730360588249257141021928303698998173172413869120209012616127725011694073776397323152308042901295473795668903381084242826972550955874444728376885047703081886779500797012387244273935316825907224450498144834363178739958946445213058542648023402754174870662090318494750852499346613742962681580912040416820534922844054699413786943817501296558153664148603689365557192259322567441431185111127664687661769184371416560514428494960802980269481503924455440519939704900192184328960354754393251630423332571191859511641499244066338454014318887442400622470182590987806817707976226171842829640830867706425873920311296086907579413993004920938069193832617159375716352:ℕ) / 2^(174*i)
  (record%154742504910672534362390528,record/154742504910672534362390528%154742504910672534362390528)

def faceGrid_p : ExponentGrid 32 := ⟨⟨fun i => gridData_p i.val⟩,fun i => gridScales_p i.val⟩

theorem faceGrid_p_valid : faceGrid_p.Valid (rLower+1) (rUpper+1) := by decide +kernel

private def gridData_rsub (i : ℕ) : ℕ × ℕ :=
  let record := (14433504101178409084548863234186851451162451270966130437718728489985142703879129671929559150628718892362526415368473992728164569412973943933247655952379441788314368351267761287446212218674405727842664113968312120601605141902144405814402860766069049692800964243107149853846238175074272863588700556389853914429287802844289686263137315993281078099771943967030933710998813743530077365961852482334223949107715868976605473680193426060927786136553488643336995772968918841737444333611832159315013800105827970369955873748580136607750116602367044647812533629047491086602602252816143200865563140817621938420903085124808736085728883209973866524522589933279867741941054951129388235621968400605959616242279702675388006679242566790778561956637268732263290902735739395432566973644319631129764270385297304290100826054014089114125187219270815809957417993107392508146044599858637456238856806400:ℕ) / 2^(88*i)
  (record%17592186044416,record/17592186044416%17592186044416)

private def gridScales_rsub (i : ℕ) : ℕ × ℕ :=
  let record := (28298614794608813010543716472368606852202861010728211599662409331769490633515582684816793370806205891377643441140342958181694064178849848965044800273035693790887773156243400271642212890047616503734390011510757087061350442613376112461362089964972228683051675360668400221946069518745720665073366591382011064090673629399026836043784616610303960430419072075123627218935184796040543431404548528540520398713336306648478204404609886301085519459612101304815906214222218197189610462138597407584248836242699835331544310188853254333283185649977179483024119661161470306623281247549879703948971863024730037634612289037320943869353003299676455459342312671707452809553704448554745055383320539027470446497549476268250147059478546111930918719924453402231409302559347369893935315397915772272222508720887031315590373843586351442356484823922307769912122992208344318186539277701463063985995452281917909488811700945945401449163597306345926500730333744088381738951757728122385309573498389627864370170114036042843913353805349608072632525629805306549077432351171214046940953263851554054818920638500551923215779370139429925113106642783262896072451929538310100412988174183697274617489532211223640295302112511988890977324894689452087500816280752919876388587169188867244370832152622474763075634243970049635293406178945933586715314485885378449987771488340532909941822033054789303192787407663373212541487762849737210841421433334308067742441878439218744097445052106960860577974946710737510652904307269827164968561093237314944507879664612351759905748218295209975900372739501743399493695641737490023980517797483504253504725443638290502248228311555510175975886331762570151605894864694743143526100680909784020549121514927904792725010860448294668719134829906185838535153713216631582698814231845761342185210688090880778039612306212552082232555216429504214917716778109732587382518264248840509134213016044607563721295422402672907171159011907600134260820198110252668895378141795875242971537927626514711293754187063180086283573655214285141887057931859359946680649164660467177816536340149837362530802687015321986214596072949635250009213490158559034085068878384404977290826141248383255889555594499884562795315510663348322120375037319938196544139705463264535118030:ℕ) / 2^(110*i)
  (record%36028797018963968,record/36028797018963968%36028797018963968)

def faceGrid_rsub : ExponentGrid 32 := ⟨⟨fun i => gridData_rsub i.val⟩,fun i => gridScales_rsub i.val⟩

theorem faceGrid_rsub_valid : faceGrid_rsub.Valid (rLower-1) (rUpper-1) := by decide +kernel

private def gridData_qsub (i : ℕ) : ℕ × ℕ :=
  let record := (13239721753256785003616160340614228128045312827248500792713721592955342605354631575530777308126987357190563986348045217770684630873665670619319904218982076941289026442377753554565847266245994114733659494063646856252465078542127391599061522463742535545901538715895537219099002056807811768964791050902137035999910261031766433905572046410077322427771739954710791108418442119215175178046980974942806557972656189348062551078183771489322341048333043941561690387647076925647488117869774599076888752245350926068888980376830515444882857161478515701745542861877673870504665832666690226551154274815022979993961751203031191311856006601949311238245019651247999815065511919170298870112543687735012955162221738240836320095558258642441672733263447897767345396719063028012719379221826021996725329916471985001413416307254726372327319161631187669976760998590369166134642775118669777702130720768:ℕ) / 2^(88*i)
  (record%17592186044416,record/17592186044416%17592186044416)

private def gridScales_qsub (i : ℕ) : ℕ × ℕ :=
  let record := (59965240564943093893655543012530350805835839531902978209627527830179966646086271874464099990924787719412483648948802039692653438485081071766803717424574045896231639669362860468346795219580293922291326524328117981393860535280936819512365029311425244840356939993843698040868871785200285291049644489236006840640292641260424959661921339866463314079995430104964012910185796269364163756013312842269404975268494955650424934859185019102372819583876562114989029909458591212494535410191360601979301980094810437090810381885892839202947043196768157696424755068023089309345319409425045690728685723166614799742438910345254522542886923901077628260134950563929894921542872163239894458509842384828248937684409958484925349558870459181918459326192087489716145255340954705910988458507921949776159434745005282426419948965555348183691419108768510066659987096849531252032474793641149434480821784867463451550157358942411212534095862278281588646423666272022495051191464428920996860313575936030521132918607789329885724198084787035471631435942152257166336208159061292962612858949907984326397345187656515670092528450825285740987180598576780801344808543991619890914244782490522771608992972051358298057068821478141355886186486065769590000061785378291250401144161520914721033285211633912069908719751658802654657919537435135286825723555227318479335438706078314686611285563484546035525779388272410841032677638479050169522366754368897716511801959825091710783156330482033645799593129124919562008413062300747158349043099193394318320655925872806305478771736966314879887155311678086666473478433299934054820697025136683652584250096729619170848193231714475788768892519839553966989023775573834947563201512277009556579858028202263543249482603385086443636219971896871471760508112811956189984722894094008180499755925261841535501733609167953272104361016880621819586047135011195360178793395616712204258206992551049680832260327331263590662722584222965425798354076915752587540373390290767936392943160918243304441957732181990734942952780430649115703774344753119672266381113592220365236841393792353948789026127649863861694091902843918669559948738691153056649565792947434450084832745635136:ℕ) / 2^(106*i)
  (record%9007199254740992,record/9007199254740992%9007199254740992)

def faceGrid_qsub : ExponentGrid 32 := ⟨⟨fun i => gridData_qsub i.val⟩,fun i => gridScales_qsub i.val⟩

theorem faceGrid_qsub_valid : faceGrid_qsub.Valid (qLower-1) (qUpper-1) := by decide +kernel

def faceCriticalGrids : Grids 32 := ⟨faceGrid_q,faceGrid_r,faceGrid_p,faceGrid_rsub,faceGrid_qsub,⟨rLower+1,rUpper+1⟩⟩

theorem faceCriticalGrids_valid : faceCriticalGrids.ValidCritical :=

  ⟨faceGrid_q_valid,faceGrid_r_valid,faceGrid_p_valid,faceGrid_rsub_valid,faceGrid_qsub_valid,rfl⟩


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def faceChartSecond (i : Fin 3) : Fin 3 := ![1,0,0] i
def faceChartThird (i : Fin 3) : Fin 3 := ![2,2,1] i
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
noncomputable def faceChartMargin (q : ℝ) (β : Fin 3 → ℝ) (i : Fin 3)
    (u : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let j := faceChartSecond i
  let k := faceChartThird i
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  β i+β j*U^(variationP q)+β k*V^(variationP q)-moment q (U^(variationR q)+V^(variationR q)-1)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def seamFaceRatios (h τ : ℝ) : Fin 3 → ℝ := ![1-h,1-τ,τ]
end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

noncomputable def seamWingBeta (h τ : ℝ) : Fin 3 → ℝ :=
  let a := -239/500-(227/250)*τ+(3277/1000)*h
  let b := 213/500+(713/500)*τ-(3237/1000)*h
  ![a,b,1-a-b]

noncomputable def seamWingBetaSlope (dh dt : ℝ) : Fin 3 → ℝ :=
  let a := -(227/250)*dt+(3277/1000)*dh
  let b := (713/500)*dt-(3237/1000)*dh
  ![a,b,-a-b]

def seamFaceRatiosSlope (dh dt : ℝ) : Fin 3 → ℝ := ![-dh,-dt,dt]

theorem seamWingBeta_sum (h τ : ℝ) : ∑ i,seamWingBeta h τ i=1 := by
  rw [Fin.sum_univ_three]
  let a : ℝ := -239/500-(227/250)*τ+(3277/1000)*h
  let b : ℝ := 213/500+(713/500)*τ-(3237/1000)*h
  change a+b+(1-a-b)=1
  ring

theorem seamWingBeta_continuous : Continuous (fun p : ℝ × ℝ => seamWingBeta p.1 p.2) := by
  apply continuous_pi
  intro i
  let a (p : ℝ×ℝ) := -239/500-(227/250)*p.2+(3277/1000)*p.1
  let b (p : ℝ×ℝ) := 213/500+(713/500)*p.2-(3237/1000)*p.1
  fin_cases i
  · change Continuous a
    dsimp [a]
    fun_prop
  · change Continuous b
    dsimp [b]
    fun_prop
  · change Continuous (fun p => 1-a p-b p)
    dsimp [a,b]
    fun_prop

theorem hasDerivAt_seamWingBeta {h τ : ℝ → ℝ} {dh dt s : ℝ}
    (hh : HasDerivAt h dh s) (ht : HasDerivAt τ dt s) (i : Fin 3) :
    HasDerivAt (fun v => seamWingBeta (h v) (τ v) i) (seamWingBetaSlope dh dt i) s := by
  have A := ((ht.const_mul (-(227/250))).add (hh.const_mul (3277/1000))).const_add (-239/500)
  have B := ((ht.const_mul (713/500)).sub (hh.const_mul (3237/1000))).const_add (213/500)
  have A' : HasDerivAt (fun v => -239/500-(227/250)*τ v+(3277/1000)*h v)
      (-(227/250)*dt+(3277/1000)*dh) s := by
    convert A using 1 <;> first | rfl | (funext x; simp [Pi.add_apply]; ring)
  have B' : HasDerivAt (fun v => 213/500+(713/500)*τ v-(3237/1000)*h v)
      ((713/500)*dt-(3237/1000)*dh) s := by
    convert B using 1 <;> first | rfl | (funext x; simp [Pi.sub_apply]; ring)
  fin_cases i
  · exact A'
  · exact B'
  · exact (A'.const_sub 1).sub B'

theorem hasDerivAt_seamFaceRatios {h τ : ℝ → ℝ} {dh dt s : ℝ}
    (hh : HasDerivAt h dh s) (ht : HasDerivAt τ dt s) (i : Fin 3) :
    HasDerivAt (fun v => seamFaceRatios (h v) (τ v) i) (seamFaceRatiosSlope dh dt i) s := by
  fin_cases i
  · exact hh.const_sub 1
  · exact ht.const_sub 1
  · exact ht

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def seamWingParameters (h τ : ℝ) : Prop :=
  h∈Icc (3/50:ℝ) (2/11) ∧ τ∈Icc (13/100:ℝ) (1/2) ∧ h≤τ ∧
    (87/1250)*(2-h)≤τ ∧ ¬(6/53<h ∧ (1/10)*(2-h)<τ)

def seamWingChart (i : Fin 3) : Prop :=
  ∀ h τ : ℝ, seamWingParameters h τ → ∀ t∈Icc (0:ℝ) 1,
    0<faceChartMargin criticalQ (seamWingBeta h τ) i (seamFaceRatios h τ) t
end HlawkaSchatten.Threshold
end

section
open Filter Set
open scoped Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6500000

theorem seam_hasDerivAt_positive_power {p : ℝ} (hp : 1<p) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y)^p) (p*(max 0 x)^(p-1)) x := by
  have hp0 : p≠0 := (zero_lt_one.trans hp).ne'
  have hp1 : p-1≠0 := (sub_pos.mpr hp).ne'
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [max_eq_left h.le,Real.zero_rpow hp1,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_left (show y≤0 from hy.le),Real.zero_rpow hp0]
  · rw [max_self,Real.zero_rpow hp1,mul_zero,hasDerivAt_iff_tendsto_slope_left_right]
    have hC : HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 0 := hasDerivAt_const 0 0
    have hP : HasDerivAt (fun y : ℝ => y^p) 0 0 := by
      simpa only [Real.zero_rpow hp1,mul_zero] using
        (Real.hasDerivAt_rpow_const (x:=0) (p:=p) (Or.inr hp.le))
    constructor
    · refine ((hasDerivAt_iff_tendsto_slope_left_right.mp hC).1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y∈Iio (0:ℝ))
      simp [slope_def_field,max_eq_left (show y≤0 from (show y<0 from hy).le),Real.zero_rpow hp0]
    · refine ((hasDerivAt_iff_tendsto_slope_left_right.mp hP).2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y∈Ioi (0:ℝ))
      simp [slope_def_field,max_eq_right (show 0≤y from (show 0<y from hy).le)]
  · rw [max_eq_right h.le]
    apply (Real.hasDerivAt_rpow_const (Or.inr hp.le)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_right (show 0≤y from hy.le)]

def seamWingSkewX (h τ z : ℝ) : ℝ := 1-h+(1-τ)*z
def seamWingSkewY (h τ z : ℝ) : ℝ := 1-h-τ*z

noncomputable def seamWingSkewMargin (q h τ z : ℝ) : ℝ :=
  let x := max 0 (seamWingSkewX h τ z)
  let y := max 0 (seamWingSkewY h τ z)
  let β := seamWingBeta h τ
  β 0+β 1*y^(variationP q)+β 2*x^(variationP q)-moment q (x^(variationR q)+y^(variationR q)-1)

noncomputable def seamWingSkewSlope (q h τ z dh dτ dz : ℝ) : ℝ :=
  let x := max 0 (seamWingSkewX h τ z)
  let y := max 0 (seamWingSkewY h τ z)
  let dx := -dh-dτ*z+(1-τ)*dz
  let dy := -dh-dτ*z-τ*dz
  let β := seamWingBeta h τ
  let dβ := seamWingBetaSlope dh dτ
  let J := signedMoment q (x^(variationR q)+y^(variationR q)-1)
  let fx := variationP q*x^(variationR q-1)*(β 2*x-J)
  let fy := variationP q*y^(variationR q-1)*(β 1*y-J)
  dβ 0*(1-x^(variationP q))+dβ 1*(y^(variationP q)-x^(variationP q))+fx*dx+fy*dy

theorem seamWingSkewSlope_linear (q h τ z dh dτ dz : ℝ) :
    seamWingSkewSlope q h τ z dh dτ dz =
      dh*seamWingSkewSlope q h τ z 1 0 0+dτ*seamWingSkewSlope q h τ z 0 1 0+
        dz*seamWingSkewSlope q h τ z 0 0 1 := by
  simp only [seamWingSkewSlope,seamWingBetaSlope,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

noncomputable def seamSkewMarginWith (q : ℝ) (β : Fin 3 → ℝ) (h τ z : ℝ) : ℝ :=
  let x := max 0 (seamWingSkewX h τ z)
  let y := max 0 (seamWingSkewY h τ z)
  β 0+β 1*y^(variationP q)+β 2*x^(variationP q)-moment q (x^(variationR q)+y^(variationR q)-1)

noncomputable def seamSkewSlopeWith (q : ℝ) (β dβ : Fin 3 → ℝ) (h τ z dh dτ dz : ℝ) : ℝ :=
  let x := max 0 (seamWingSkewX h τ z)
  let y := max 0 (seamWingSkewY h τ z)
  let dx := -dh-dτ*z+(1-τ)*dz
  let dy := -dh-dτ*z-τ*dz
  let J := signedMoment q (x^(variationR q)+y^(variationR q)-1)
  let fx := variationP q*x^(variationR q-1)*(β 2*x-J)
  let fy := variationP q*y^(variationR q-1)*(β 1*y-J)
  dβ 0*(1-x^(variationP q))+dβ 1*(y^(variationP q)-x^(variationP q))+fx*dx+fy*dy

theorem hasDerivAt_seamSkewMarginWith {q : ℝ} (hq : 1<q) (hq₂ : q<2)
    {h τ z : ℝ → ℝ} {dh dτ dz s : ℝ} (hh : HasDerivAt h dh s) (ht : HasDerivAt τ dτ s)
    (hz : HasDerivAt z dz s) {β : ℝ → Fin 3 → ℝ} {dβ : Fin 3 → ℝ}
    (hβ : ∀ i, HasDerivAt (fun v => β v i) (dβ i) s) (hSum : dβ 2= -dβ 0-dβ 1) :
    HasDerivAt (fun v => seamSkewMarginWith q (β v) (h v) (τ v) (z v))
      (seamSkewSlopeWith q (β s) dβ (h s) (τ s) (z s) dh dτ dz) s := by
  let x (v : ℝ) := seamWingSkewX (h v) (τ v) (z v)
  let y (v : ℝ) := seamWingSkewY (h v) (τ v) (z v)
  let X := max 0 (x s)
  let Y := max 0 (y s)
  let dx := -dh-dτ*(z s)+(1-τ s)*dz
  let dy := -dh-dτ*(z s)-τ s*dz
  have hx : HasDerivAt x dx s := by
    convert ((hh.const_sub 1).add ((ht.const_sub 1).mul hz)) using 1 <;>
      first | rfl | simp [dx]; ring
  have hy : HasDerivAt y dy s := by
    convert ((hh.const_sub 1).sub (ht.mul hz)) using 1 <;>
      first | rfl | simp [dy]; ring
  let r := variationR q
  let p := variationP q
  have hr : 1<r := variationR_gt_one hq hq₂
  have hp : 1<p := by change 1<r+1; linarith only [hr]
  have hpEq : q*r=p := variationP_eq hq
  have hXP := (seam_hasDerivAt_positive_power hp (x s)).comp s hx
  have hYP := (seam_hasDerivAt_positive_power hp (y s)).comp s hy
  have hXR := (seam_hasDerivAt_positive_power hr (x s)).comp s hx
  have hYR := (seam_hasDerivAt_positive_power hr (y s)).comp s hy
  have hS := (hXR.add hYR).sub_const (1:ℝ)
  have hM := (hasDerivAt_moment hq (X^r+Y^r-1)).comp s hS
  have H := (((hβ 0).add ((hβ 1).mul hYP)).add ((hβ 2).mul hXP)).sub hM
  have hZ (x : ℝ) (hx : 0≤x) : x^(p-1)=x*x^(r-1) := by
    have H : p-1=(1:ℝ)+(r-1) := by change r+1-1=1+(r-1); ring
    rw [H,Real.rpow_add' hx (by linarith only [hr]),Real.rpow_one]
  convert H using 1 <;> first | rfl | skip
  change _ = dβ 0+(dβ 1*Y^p+β s 1*(p*Y^(p-1)*dy))+(dβ 2*X^p+β s 2*(p*X^(p-1)*dx))-
      q*signedMoment q (X^r+Y^r-1)*(r*X^(r-1)*dx+r*Y^(r-1)*dy)
  rw [hZ X (le_max_left _ _),hZ Y (le_max_left _ _)]
  rw [hSum]
  change dβ 0*(1-X^p)+dβ 1*(Y^p-X^p)+
    p*X^(r-1)*(β s 2*X-signedMoment q (X^r+Y^r-1))*dx+
    p*Y^(r-1)*(β s 1*Y-signedMoment q (X^r+Y^r-1))*dy = _
  linear_combination (X^(r-1)*dx+Y^(r-1)*dy)*signedMoment q (X^r+Y^r-1)*hpEq

theorem hasDerivAt_seamWingSkewMargin {q : ℝ} (hq : 1<q) (hq₂ : q<2)
    {h τ z : ℝ → ℝ} {dh dτ dz s : ℝ} (hh : HasDerivAt h dh s) (ht : HasDerivAt τ dτ s)
    (hz : HasDerivAt z dz s) :
    HasDerivAt (fun v => seamWingSkewMargin q (h v) (τ v) (z v))
      (seamWingSkewSlope q (h s) (τ s) (z s) dh dτ dz) s :=
  hasDerivAt_seamSkewMarginWith hq hq₂ hh ht hz (hasDerivAt_seamWingBeta hh ht) rfl


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def seamBoxMid (b : FaceBox) (i : Fin 3) : ℝ := faceBoxMidpoint (b i)
noncomputable def seamBoxDirection (b : FaceBox) (v : Fin 3 → ℝ) (i : Fin 3) : ℝ := v i-seamBoxMid b i
noncomputable def seamBoxPath (b : FaceBox) (v : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) : ℝ :=
  seamBoxMid b i+s*seamBoxDirection b v i

theorem seamBox_path_contains {b : FaceBox} {v : Fin 3 → ℝ} (hv : b.Contains v)
    {s : ℝ} (hs : s∈Icc (0:ℝ) 1) : b.Contains (seamBoxPath b v s) := by
  intro i
  have hi := hv i
  have hm₀ : ((b i).lo:ℝ)≤seamBoxMid b i := by
    dsimp [seamBoxMid,faceBoxMidpoint]
    push_cast
    linarith only [hi.1,hi.2]
  have hm₁ : seamBoxMid b i≤((b i).hi:ℝ) := by
    dsimp [seamBoxMid,faceBoxMidpoint]
    push_cast
    linarith only [hi.1,hi.2]
  change ((b i).lo:ℝ)≤seamBoxPath b v s i ∧ seamBoxPath b v s i≤((b i).hi:ℝ)
  rw [show seamBoxPath b v s i=(1-s)*seamBoxMid b i+s*v i by
    dsimp [seamBoxPath,seamBoxDirection]; ring]
  constructor
  · have H := mul_le_mul_of_nonneg_left hm₀ (sub_nonneg.mpr hs.2)
    have J := mul_le_mul_of_nonneg_left hi.1 hs.1
    linarith only [H,J]
  · have H := mul_le_mul_of_nonneg_left hm₁ (sub_nonneg.mpr hs.2)
    have J := mul_le_mul_of_nonneg_left hi.2 hs.1
    linarith only [H,J]

theorem seamBox_abs_direction {b : FaceBox} {v : Fin 3 → ℝ} (hv : b.Contains v) (i : Fin 3) :
    |seamBoxDirection b v i|≤((b i).radius:ℝ) := by
  change |v i-(faceBoxMidpoint (b i):ℝ)|≤((b i).radius:ℝ)
  rw [abs_le,RatInterval.radius,faceBoxMidpoint]
  push_cast
  exact ⟨by linarith only [(hv i).1],by linarith only [(hv i).2]⟩

theorem hasDerivAt_seamBoxPath (b : FaceBox) (v : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => seamBoxPath b v t i) (seamBoxDirection b v i) s := by
  simpa only [seamBoxPath,id_eq,one_mul] using
    (((hasDerivAt_id s).mul_const (seamBoxDirection b v i)).const_add (seamBoxMid b i))

theorem seamBox_taylor_positive {b : FaceBox} {v : Fin 3 → ℝ} {F : (Fin 3 → ℝ) → ℝ}
    {D : ℝ → ℝ} {E : ℝ}
    (hD : ∀ s∈Icc (0:ℝ) 1, HasDerivAt (fun t => F (seamBoxPath b v t)) (D s) s)
    (hB : ∀ s∈Icc (0:ℝ) 1, -E≤D s) (hMid : E<F (seamBoxMid b)) :
    0<F v := by
  let G (s : ℝ) := F (seamBoxPath b v s)+E*s
  have hG (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : HasDerivAt G (D s+E) s := by
    convert (hD s hs).add ((hasDerivAt_id s).const_mul E) using 1 <;>
      first | rfl | simp [G,id_eq]
  have hMono : MonotoneOn G (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hG s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hG s (interior_subset hs)).deriv]
    linarith only [hB s (interior_subset hs)]
  have h0 : seamBoxPath b v 0=seamBoxMid b := by funext i; simp [seamBoxPath]
  have h1 : seamBoxPath b v 1=v := by
    funext i
    dsimp [seamBoxPath,seamBoxDirection]
    ring
  have H := hMono (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  change F (seamBoxPath b v 0)+E*0≤F (seamBoxPath b v 1)+E*1 at H
  rw [h0,h1,mul_zero,add_zero,mul_one] at H
  linarith only [H,hMid]


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace SeamWingIntervals

local notation "C" => CheckedInterval
local notation "c" => CheckedInterval.point

def positive (a : C) : C := ⟨⟨max 0 a.fixed.lo,max 0 a.fixed.hi⟩,a.ok⟩

theorem positive_bounds {a : C} {x : ℝ} (hx : a.Bounds x) : (positive a).Bounds (max 0 x) := by
  intro h
  have hC := FixedInterval.contains_iff.mp (hx h)
  apply FixedInterval.contains_iff.mpr
  unfold FixedInterval.Contains at hC ⊢
  change ((max 0 a.fixed.lo : ℤ):ℝ)≤(fixedScale:ℝ)*max 0 x ∧
    (fixedScale:ℝ)*max 0 x≤((max 0 a.fixed.hi : ℤ):ℝ)
  push_cast
  rw [mul_max_of_nonneg _ _ (by positivity),mul_zero]
  exact ⟨max_le_max le_rfl hC.1,max_le_max le_rfl hC.2⟩

def budget (h τ : C) : Fin 3 → C :=
  let a := c (-239/500)-c (227/250)*τ+c (3277/1000)*h
  let b := c (213/500)+c (713/500)*τ-c (3237/1000)*h
  ![a,b,c 1-a-b]

theorem budget_bounds {H T : C} {h τ : ℝ} (hH : H.Bounds h) (hT : T.Bounds τ) :
    ∀ i,(budget H T i).Bounds (seamWingBeta h τ i) := by
  have point (a : ℚ) : (c a).Bounds (a:ℝ) := CheckedInterval.point_bounds a
  have A := CheckedInterval.add_bounds
    (CheckedInterval.sub_bounds (point (-239/500)) (CheckedInterval.mul_bounds (point (227/250)) hT))
    (CheckedInterval.mul_bounds (point (3277/1000)) hH)
  have B := CheckedInterval.sub_bounds
    (CheckedInterval.add_bounds (point (213/500)) (CheckedInterval.mul_bounds (point (713/500)) hT))
    (CheckedInterval.mul_bounds (point (3237/1000)) hH)
  have D := CheckedInterval.sub_bounds (CheckedInterval.sub_bounds (point 1) A) B
  push_cast at A B D
  intro i
  fin_cases i
  · exact A
  · exact B
  · exact D

def rawX (h τ z : C) : C := c 1-h+(c 1-τ)*z
def rawY (h τ z : C) : C := c 1-h-τ*z

theorem xy_bounds {H T Z : C} {h τ z : ℝ} (hH : H.Bounds h) (hT : T.Bounds τ) (hZ : Z.Bounds z) :
    (rawX H T Z).Bounds (seamWingSkewX h τ z) ∧
      (rawY H T Z).Bounds (seamWingSkewY h τ z) := by
  have h1 : (c 1).Bounds (1:ℝ) := by exact_mod_cast CheckedInterval.point_bounds 1
  have H := CheckedInterval.sub_bounds h1 hH
  exact ⟨CheckedInterval.add_bounds H (CheckedInterval.mul_bounds (CheckedInterval.sub_bounds h1 hT) hZ),
    CheckedInterval.sub_bounds H (CheckedInterval.mul_bounds hT hZ)⟩

def margin {n : ℕ} (G : FaceIntervals.Grids n) (hn : 0<n) (h τ z : C) : C :=
  let x := positive (rawX h τ z)
  let y := positive (rawY h τ z)
  let β := budget h τ
  let S := CheckedInterval.power G.r hn x+CheckedInterval.power G.r hn y-c 1
  β 0+β 1*CheckedInterval.power G.p hn y+β 2*CheckedInterval.power G.p hn x-
    CheckedInterval.power G.q hn S.absolute

theorem margin_bounds {n : ℕ} {G : FaceIntervals.Grids n} {hn : 0<n} {q : ℝ} (hG : G.Sound hn q)
    {H T Z : C} {h τ z : ℝ} (hH : H.Bounds h) (hT : T.Bounds τ) (hZ : Z.Bounds z) :
    (margin G hn H T Z).Bounds (seamWingSkewMargin q h τ z) := by
  have h1 : (c 1).Bounds (1:ℝ) := by exact_mod_cast CheckedInterval.point_bounds 1
  have hXY := xy_bounds hH hT hZ
  have hx := positive_bounds hXY.1
  have hy := positive_bounds hXY.2
  have β := budget_bounds hH hT
  have hSum := CheckedInterval.sub_bounds (CheckedInterval.add_bounds (hG.rBound hx) (hG.rBound hy)) h1
  exact CheckedInterval.sub_bounds (CheckedInterval.add_bounds
    (CheckedInterval.add_bounds (β 0) (CheckedInterval.mul_bounds (β 1) (hG.pBound hy)))
    (CheckedInterval.mul_bounds (β 2) (hG.pBound hx))) (hG.qBound (CheckedInterval.absolute_bounds hSum))

def slope {n : ℕ} (G : FaceIntervals.Grids n) (hn : 0<n) (h τ z : C) (axis : Fin 3) : C :=
  let x := positive (rawX h τ z)
  let y := positive (rawY h τ z)
  let β := budget h τ
  let xp := CheckedInterval.power G.p hn x
  let yp := CheckedInterval.power G.p hn y
  let S := CheckedInterval.power G.r hn x+CheckedInterval.power G.r hn y-c 1
  let J := CheckedInterval.signed G.qsub hn S
  let P := CheckedInterval.input G.pRange
  let fx := P*CheckedInterval.power G.rsub hn x*(β 2*x-J)
  let fy := P*CheckedInterval.power G.rsub hn y*(β 1*y-J)
  ![c (3277/1000)*(c 1-xp)-c (3237/1000)*(yp-xp)-fx-fy,
    c (-227/250)*(c 1-xp)+c (713/500)*(yp-xp)-z*(fx+fy),
    (c 1-τ)*fx-τ*fy] axis

noncomputable def realSlope (q : ℝ) (v : Fin 3 → ℝ) (axis : Fin 3) : ℝ :=
  seamWingSkewSlope q (v 0) (v 1) (v 2) (if axis=0 then 1 else 0)
    (if axis=1 then 1 else 0) (if axis=2 then 1 else 0)

theorem slope_bounds {n : ℕ} {G : FaceIntervals.Grids n} {hn : 0<n} {q : ℝ} (hG : G.Sound hn q)
    {H T Z : C} {v : Fin 3 → ℝ} (hH : H.Bounds (v 0)) (hT : T.Bounds (v 1)) (hZ : Z.Bounds (v 2))
    (axis : Fin 3) : (slope G hn H T Z axis).Bounds (realSlope q v axis) := by
  have P (a : ℚ) : (c a).Bounds (a:ℝ) := CheckedInterval.point_bounds a
  have h1 : (c 1).Bounds (1:ℝ) := by exact_mod_cast P 1
  have hXY := xy_bounds hH hT hZ
  have hx := positive_bounds hXY.1
  have hy := positive_bounds hXY.2
  have xp := hG.pBound hx
  have yp := hG.pBound hy
  have hSum := CheckedInterval.sub_bounds (CheckedInterval.add_bounds (hG.rBound hx) (hG.rBound hy)) h1
  have hJ := hG.qsubBound hSum
  have hp := CheckedInterval.input_bounds hG.pValue
  have β := budget_bounds hH hT
  have fx := CheckedInterval.mul_bounds (CheckedInterval.mul_bounds hp (hG.rsubBound hx))
    (CheckedInterval.sub_bounds (CheckedInterval.mul_bounds (β 2) hx) hJ)
  have fy := CheckedInterval.mul_bounds (CheckedInterval.mul_bounds hp (hG.rsubBound hy))
    (CheckedInterval.sub_bounds (CheckedInterval.mul_bounds (β 1) hy) hJ)
  have dm := CheckedInterval.sub_bounds h1 xp
  have df := CheckedInterval.sub_bounds yp xp
  have A := CheckedInterval.sub_bounds (CheckedInterval.sub_bounds
    (CheckedInterval.sub_bounds (CheckedInterval.mul_bounds (P (3277/1000)) dm)
      (CheckedInterval.mul_bounds (P (3237/1000)) df)) fx) fy
  have B := CheckedInterval.sub_bounds (CheckedInterval.add_bounds
    (CheckedInterval.mul_bounds (P (-227/250)) dm) (CheckedInterval.mul_bounds (P (713/500)) df))
    (CheckedInterval.mul_bounds hZ (CheckedInterval.add_bounds fx fy))
  have D := CheckedInterval.sub_bounds (CheckedInterval.mul_bounds (CheckedInterval.sub_bounds h1 hT) fx)
    (CheckedInterval.mul_bounds hT fy)
  push_cast at A B
  fin_cases axis
  · change (slope G hn H T Z 0).Bounds (seamWingSkewSlope q (v 0) (v 1) (v 2) 1 0 0)
    refine fun ok => ?_
    convert A ok using 1 <;> first | rfl |
      (simp [seamWingSkewSlope,seamWingBetaSlope,Matrix.cons_val_one] <;> ring)
  · change (slope G hn H T Z 1).Bounds (seamWingSkewSlope q (v 0) (v 1) (v 2) 0 1 0)
    refine fun ok => ?_
    convert B ok using 1 <;> first | rfl |
      (simp [seamWingSkewSlope,seamWingBetaSlope,Matrix.cons_val_one] <;> ring)
  · change (slope G hn H T Z 2).Bounds (seamWingSkewSlope q (v 0) (v 1) (v 2) 0 0 1)
    refine fun ok => ?_
    convert D ok using 1 <;> first | rfl |
      (simp [seamWingSkewSlope,seamWingBetaSlope,Matrix.cons_val_one] <;> ring)

end SeamWingIntervals

end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 7000000

namespace SeamWingIntervals

def validDomain (v : Fin 3 → ℝ) : Prop :=
  v 0≤v 1 ∧ (87/1250)*(2-v 0)≤v 1 ∧
    ¬(6/53<v 0 ∧ (1/10)*(2-v 0)<v 1) ∧
    0≤seamWingSkewX (v 0) (v 1) (v 2) ∧ 0≤seamWingSkewY (v 0) (v 1) (v 2)

def Outside (b : FaceBox) : Prop :=
  (b 1).hi<(b 0).lo ∨ (b 1).hi<(87/1250)*(2-(b 0).hi) ∨
    (6/53<(b 0).lo ∧ (1/10)*(2-(b 0).lo)<(b 1).lo) ∨
    (rawX (CheckedInterval.input (b 0)) (CheckedInterval.input (b 1)) (CheckedInterval.input (b 2))).range.hi<0 ∨
    (rawY (CheckedInterval.input (b 0)) (CheckedInterval.input (b 1)) (CheckedInterval.input (b 2))).range.hi<0

instance (b : FaceBox) : Decidable (Outside b) := by unfold Outside; infer_instance

theorem outside_sound {b : FaceBox} {v : Fin 3 → ℝ}
    (h : Outside b) (hv : b.Contains v) (hD : validDomain v) : False := by
  rcases h with h | h | h | h | h
  · have H : ((b 1).hi:ℝ)<(b 0).lo := by exact_mod_cast h
    linarith only [H,(hv 1).2,(hv 0).1,hD.1]
  · have H : ((b 1).hi:ℝ)<(((87/1250:ℚ)*(2-(b 0).hi)):ℝ) := by exact_mod_cast h
    push_cast at H
    linarith only [H,(hv 1).2,(hv 0).2,hD.2.1]
  · have H : ((6/53:ℚ):ℝ)<(b 0).lo := by exact_mod_cast h.1
    have W : (((1/10:ℚ)*(2-(b 0).lo)):ℝ)<(b 1).lo := by exact_mod_cast h.2
    push_cast at H W
    exact hD.2.2.1 ⟨H.trans_le (hv 0).1,by linarith only [W,(hv 0).1,(hv 1).1]⟩
  · have E := (xy_bounds (CheckedInterval.input_bounds (hv 0)) (CheckedInterval.input_bounds (hv 1))
      (CheckedInterval.input_bounds (hv 2))).1 rfl
    have H := (show (0:ℝ)≤seamWingSkewX (v 0) (v 1) (v 2) from hD.2.2.2.1).trans E.2
    exact (not_lt_of_ge H) (by exact_mod_cast h)
  · have E := (xy_bounds (CheckedInterval.input_bounds (hv 0)) (CheckedInterval.input_bounds (hv 1))
      (CheckedInterval.input_bounds (hv 2))).2 rfl
    have H := (show (0:ℝ)≤seamWingSkewY (v 0) (v 1) (v 2) from hD.2.2.2.2).trans E.2
    exact (not_lt_of_ge H) (by exact_mod_cast h)

def boxMargin (b : FaceBox) (center : Bool) : CheckedInterval :=
  let I (i : Fin 3) := if center then CheckedInterval.point (faceBoxMidpoint (b i))
    else CheckedInterval.input (b i)
  margin faceCriticalGrids (by decide) (I 0) (I 1) (I 2)

def boxSlope (b : FaceBox) (axis : Fin 3) : CheckedInterval :=
  slope faceCriticalGrids (by decide) (CheckedInterval.input (b 0)) (CheckedInterval.input (b 1))
    (CheckedInterval.input (b 2)) axis

def cost (b : FaceBox) (axis : Fin 3) : ℚ := (b axis).radius*(boxSlope b axis).range.absUpper

def Positive (b : FaceBox) : Prop := (boxMargin b false).ok=true ∧ 0<(boxMargin b false).range.lo

def Taylor (b : FaceBox) : Prop :=
  (boxMargin b true).ok=true ∧ (∀ i,(boxSlope b i).ok=true) ∧
    cost b 0+cost b 1+cost b 2<(boxMargin b true).range.lo

instance (b : FaceBox) : Decidable (Positive b) := by unfold Positive; infer_instance
instance (b : FaceBox) : Decidable (Taylor b) := by unfold Taylor; infer_instance

private theorem wingGrids_sound : faceCriticalGrids.Sound (by decide) criticalQ :=
  FaceIntervals.Grids.ValidCritical.sound faceCriticalGrids_valid (by decide)

theorem positive_sound {b : FaceBox} {v : Fin 3 → ℝ} (hb : Positive b) (hv : b.Contains v) :
    0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  have H := margin_bounds wingGrids_sound (CheckedInterval.input_bounds (hv 0))
    (CheckedInterval.input_bounds (hv 1)) (CheckedInterval.input_bounds (hv 2)) hb.1
  exact (show (0:ℝ)<(boxMargin b false).range.lo by exact_mod_cast hb.2).trans_le H.1

theorem taylor_sound {b : FaceBox} {v : Fin 3 → ℝ} (hb : Taylor b) (hv : b.Contains v) :
    0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  let f (v : Fin 3 → ℝ) := seamWingSkewMargin criticalQ (v 0) (v 1) (v 2)
  let d := seamBoxDirection b v
  let p := seamBoxPath b v
  let e : ℝ := (cost b 0:ℝ)+(cost b 1:ℝ)+(cost b 2:ℝ)
  let D (s : ℝ) := d 0*realSlope criticalQ (p s) 0+d 1*realSlope criticalQ (p s) 1+d 2*realSlope criticalQ (p s) 2
  apply seamBox_taylor_positive (F:=f) (D:=D) (E:=e)
  · intro s _
    have hq₁ : 1<criticalQ :=
      (by norm_num : (1:ℝ)<((780239/492276:ℚ):ℝ)).trans_le criticalQ_tight_rational_bounds.1
    have hq₂ : criticalQ<2 := criticalQ_tight_rational_bounds.2.trans_lt (by norm_num)
    have H := hasDerivAt_seamWingSkewMargin hq₁ hq₂ (hasDerivAt_seamBoxPath b v s 0)
      (hasDerivAt_seamBoxPath b v s 1) (hasDerivAt_seamBoxPath b v s 2)
    rw [seamWingSkewSlope_linear] at H
    simpa [D,realSlope,d,p] using H
  · intro s hs
    have hP := seamBox_path_contains hv hs
    have term (axis : Fin 3) : |d axis*realSlope criticalQ (p s) axis|≤(cost b axis:ℝ) := by
      have H := slope_bounds wingGrids_sound (CheckedInterval.input_bounds (hP 0))
        (CheckedInterval.input_bounds (hP 1)) (CheckedInterval.input_bounds (hP 2)) axis (hb.2.1 axis)
      have hu := RatInterval.abs_le_upper H
      have hd := seamBox_abs_direction hv axis
      rw [abs_mul]
      unfold cost
      push_cast
      exact mul_le_mul hd hu (abs_nonneg _) ((abs_nonneg _).trans hd)
    dsimp only [D,e]
    linarith only [(abs_le.mp (term 0)).1,(abs_le.mp (term 1)).1,(abs_le.mp (term 2)).1]
  · have M := margin_bounds wingGrids_sound (CheckedInterval.point_bounds (faceBoxMidpoint (b 0)))
      (CheckedInterval.point_bounds (faceBoxMidpoint (b 1))) (CheckedInterval.point_bounds (faceBoxMidpoint (b 2))) hb.1
    have E : e<((boxMargin b true).range.lo:ℝ) := by dsimp [e]; exact_mod_cast hb.2.2
    exact E.trans_le M.1

inductive Tree where
  | skip | direct | taylor
  | split (axis : Fin 3) (left right : Tree)

def Tree.Valid (b : FaceBox) : Tree → Prop
  | .skip => Outside b
  | .direct => Positive b
  | .taylor => Taylor b
  | .split axis left right => Valid (b.split axis false) left ∧ Valid (b.split axis true) right

instance Tree.validDecidable (b : FaceBox) (tree : Tree) : Decidable (tree.Valid b) :=
  match tree with
  | .skip => inferInstanceAs (Decidable (Outside b))
  | .direct => inferInstanceAs (Decidable (Positive b))
  | .taylor => inferInstanceAs (Decidable (Taylor b))
  | .split axis left right =>
    @instDecidableAnd _ _ (Tree.validDecidable (b.split axis false) left) (Tree.validDecidable (b.split axis true) right)

theorem Tree.sound {b : FaceBox} {tree : Tree} (h : tree.Valid b) {v : Fin 3 → ℝ}
    (hv : b.Contains v) (hD : validDomain v) : 0<seamWingSkewMargin criticalQ (v 0) (v 1) (v 2) := by
  induction tree generalizing b with
  | skip => exact (outside_sound h hv hD).elim
  | direct => exact positive_sound h hv
  | taylor => exact taylor_sound h hv
  | split axis left right hl hr =>
      obtain ⟨side,hs⟩ := FaceBox.split_covers hv axis
      cases side
      · exact hl h.1 hs
      · exact hr h.2 hs


end SeamWingIntervals

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold.SeamFaceIntervals
local notation "C" => CheckedInterval
local notation "c" => CheckedInterval.point
def ratios (h τ : C) : Fin 3 → C := ![c 1-h,c 1-τ,τ]

theorem ratios_bounds {H T : C} {h τ : ℝ} (hH : H.Bounds h) (hT : T.Bounds τ) :
    ∀ i,(ratios H T i).Bounds (seamFaceRatios h τ i) := by
  have h1 : (c 1).Bounds (1:ℝ) := by exact_mod_cast CheckedInterval.point_bounds 1
  intro i
  fin_cases i
  · exact CheckedInterval.sub_bounds h1 hH
  · exact CheckedInterval.sub_bounds h1 hT
  · exact hT
end HlawkaSchatten.Threshold.SeamFaceIntervals
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6500000

namespace SeamWingUnit

noncomputable def realMargin (q : ℝ) (i : Fin 3) (v : Fin 3 → ℝ) : ℝ :=
  faceChartMargin q (seamWingBeta (v 0) (v 1)) i (seamFaceRatios (v 0) (v 1)) (v 2)

noncomputable def slope (q : ℝ) (i : Fin 3) (v d : Fin 3 → ℝ) : ℝ :=
  faceSlopeWith q (seamWingBeta (v 0) (v 1)) (seamWingBetaSlope (d 0) (d 1))
    i (faceChartSecond i) (faceChartThird i) (seamFaceRatios (v 0) (v 1))
    (seamFaceRatiosSlope (d 0) (d 1)) (v 2) (d 2)

def axisVector (i : Fin 3) : Fin 3 → ℝ := fun j => if i=j then 1 else 0

theorem slope_linear (q : ℝ) (i : Fin 3) (v d : Fin 3 → ℝ) :
    slope q i v d=d 0*slope q i v (axisVector 0)+d 1*slope q i v (axisVector 1)+d 2*slope q i v (axisVector 2) := by
  have hR (k : Fin 3) :
      seamFaceRatiosSlope (d 0) (d 1) k=d 0*seamFaceRatiosSlope 1 0 k+d 1*seamFaceRatiosSlope 0 1 k := by
    fin_cases k <;> simp [seamFaceRatiosSlope,Matrix.cons_val_two] <;> ring
  have hR₀ (k : Fin 3) : seamFaceRatiosSlope 0 0 k=0 := by
    fin_cases k <;> norm_num [seamFaceRatiosSlope,Matrix.cons_val_two]
  have hB (k : Fin 3) :
      seamWingBetaSlope (d 0) (d 1) k=d 0*seamWingBetaSlope 1 0 k+d 1*seamWingBetaSlope 0 1 k := by
    fin_cases k
    · change -(227/250)*(d 1)+(3277/1000)*(d 0)=_
      simp [seamWingBetaSlope]
      ring
    · change (713/500)*(d 1)-(3237/1000)*(d 0)=_
      simp [seamWingBetaSlope]
      ring
    · change -(-(227/250)*(d 1)+(3277/1000)*(d 0))-((713/500)*(d 1)-(3237/1000)*(d 0))=_
      simp [seamWingBetaSlope,Matrix.cons_val_two]
      ring
  have hB₀ (k : Fin 3) : seamWingBetaSlope 0 0 k=0 := by
    fin_cases k
    · change -(227/250:ℝ)*0+(3277/1000)*0=0
      ring
    · change (713/500:ℝ)*0-(3237/1000)*0=0
      ring
    · change -(-(227/250:ℝ)*0+(3277/1000)*0)-((713/500)*0-(3237/1000)*0)=0
      ring
  simp only [slope,faceSlopeWith,axisVector,firstVariationU_slope,firstVariationV_slope,div_eq_mul_inv,
    if_pos rfl,if_neg (by decide : (0:Fin 3)≠1),if_neg (by decide : (0:Fin 3)≠2),
    if_neg (by decide : (1:Fin 3)≠0),if_neg (by decide : (1:Fin 3)≠2),
    if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1)]
  simp only [if_true,hR,hR₀,hB,hB₀]
  ring

theorem hasDerivAt_realMargin {q : ℝ} (hq : 1<q) (hq₂ : q<2) {i : Fin 3}
    {v : ℝ → Fin 3 → ℝ} {d : Fin 3 → ℝ} {s : ℝ}
    (hv : ∀ j, HasDerivAt (fun z => v z j) (d j) s)
    (hPositive : ∀ j,0<seamFaceRatios (v s 0) (v s 1) j) (hT : v s 2∈Icc (0:ℝ) 1) :
    HasDerivAt (fun z => realMargin q i (v z)) (slope q i (v s) d) s :=
  hasDerivAt_faceMarginWith hq hq₂ (hasDerivAt_seamFaceRatios (hv 0) (hv 1))
    (hasDerivAt_seamWingBeta (hv 0) (hv 1)) (hv 2) hPositive hT.1 hT.2

local notation "C" => CheckedInterval
local notation "c" => CheckedInterval.point

def numericalMargin (i : Fin 3) (b : FaceBox) (center : Bool) : C :=
  let I (k : Fin 3) := if center then c (faceBoxMidpoint (b k)) else CheckedInterval.input (b k)
  FaceIntervals.marginWith faceCriticalGrids (by decide) (SeamWingIntervals.budget (I 0) (I 1))
    i (faceChartSecond i) (faceChartThird i) (SeamFaceIntervals.ratios (I 0) (I 1)) (I 2)

private theorem numericalMargin_bounds (i : Fin 3) {H T U : C} {v : Fin 3 → ℝ}
    (hH : H.Bounds (v 0)) (hT : T.Bounds (v 1)) (hU : U.Bounds (v 2)) :
    (FaceIntervals.marginWith faceCriticalGrids (by decide) (SeamWingIntervals.budget H T)
      i (faceChartSecond i) (faceChartThird i) (SeamFaceIntervals.ratios H T) U).Bounds (realMargin criticalQ i v) :=
  FaceIntervals.marginWith_bounds (FaceIntervals.Grids.ValidCritical.sound faceCriticalGrids_valid (by decide))
    _ _ _ (SeamFaceIntervals.ratios_bounds hH hT) hU (SeamWingIntervals.budget_bounds hH hT)

private def βaxis (d : Fin 3) : Fin 3 → C :=
  let dh : ℚ := if d=0 then 1 else 0
  let dt : ℚ := if d=1 then 1 else 0
  let a := -(227/250)*dt+(3277/1000)*dh
  let b := (713/500)*dt-(3237/1000)*dh
  fun k => c (![a,b,-a-b] k)

private def waxis (d : Fin 3) : Fin 3 → C :=
  let dh : ℚ := if d=0 then 1 else 0
  let dt : ℚ := if d=1 then 1 else 0
  fun k => c (![-dh,-dt,dt] k)

def numericSlope (i : Fin 3) (b : FaceBox) (d : Fin 3) : C :=
  let I (j : Fin 3) := CheckedInterval.input (b j)
  FaceIntervals.slopeWith faceCriticalGrids (by decide) (SeamWingIntervals.budget (I 0) (I 1)) (βaxis d)
    i (faceChartSecond i) (faceChartThird i) (SeamFaceIntervals.ratios (I 0) (I 1)) (waxis d)
    (I 2) (c (if d=2 then 1 else 0))

private theorem numericSlope_bounds (i d : Fin 3) {b : FaceBox} {v : Fin 3 → ℝ} (hv : b.Contains v) :
    (numericSlope i b d).Bounds (slope criticalQ i v (axisVector d)) := by
  have h0 := CheckedInterval.input_bounds (hv 0)
  have h1 := CheckedInterval.input_bounds (hv 1)
  have h2 := CheckedInterval.input_bounds (hv 2)
  have hB (k : Fin 3) : (βaxis d k).Bounds (seamWingBetaSlope (axisVector d 0) (axisVector d 1) k) := by
    unfold βaxis seamWingBetaSlope axisVector
    push_cast
    fin_cases d <;> fin_cases k <;> norm_num [Matrix.cons_val_two]
    all_goals first
      | simpa using CheckedInterval.point_bounds (3277/1000)
      | simpa using CheckedInterval.point_bounds (-(3237/1000))
      | simpa using CheckedInterval.point_bounds (-(1/25))
      | simpa using CheckedInterval.point_bounds (-(227/250))
      | simpa using CheckedInterval.point_bounds (713/500)
      | simpa using CheckedInterval.point_bounds (-(259/500))
      | simpa using CheckedInterval.point_bounds 0
  have hW (k : Fin 3) : (waxis d k).Bounds (seamFaceRatiosSlope (axisVector d 0) (axisVector d 1) k) := by
    unfold waxis seamFaceRatiosSlope axisVector
    push_cast
    fin_cases d <;> fin_cases k <;> norm_num [Matrix.cons_val_two]
    all_goals first | simpa using CheckedInterval.point_bounds 0 | simpa using CheckedInterval.point_bounds 1 |
      simpa using CheckedInterval.point_bounds (-1)
  have hT : (c (if d=2 then 1 else 0)).Bounds (axisVector d 2) := by
    unfold axisVector
    split_ifs
    · simpa using CheckedInterval.point_bounds 1
    · simpa using CheckedInterval.point_bounds 0
  exact FaceIntervals.slopeWith_bounds
    (FaceIntervals.Grids.ValidCritical.sound faceCriticalGrids_valid (by decide)) _ _ _
    (SeamFaceIntervals.ratios_bounds h0 h1) hW h2 hT (SeamWingIntervals.budget_bounds h0 h1) hB

def Outside (b : FaceBox) : Prop :=
  (b 1).hi<(b 0).lo ∨ (b 1).hi<(87/1250)*(2-(b 0).hi) ∨
    (6/53<(b 0).lo ∧ (1/10)*(2-(b 0).lo)<(b 1).lo)

instance (b : FaceBox) : Decidable (Outside b) := by unfold Outside; infer_instance

theorem outside_sound {b : FaceBox} {v : Fin 3 → ℝ}
    (h : Outside b) (hv : b.Contains v) (hD : seamWingParameters (v 0) (v 1)) : False := by
  rcases h with h | h | h
  · have H : ((b 1).hi:ℝ)<(b 0).lo := by exact_mod_cast h
    linarith only [H,(hv 1).2,(hv 0).1,hD.2.2.1]
  · have H : ((b 1).hi:ℝ)<(((87/1250:ℚ)*(2-(b 0).hi)):ℝ) := by exact_mod_cast h
    push_cast at H
    linarith only [H,(hv 1).2,(hv 0).2,hD.2.2.2.1]
  · have H : ((6/53:ℚ):ℝ)<(b 0).lo := by exact_mod_cast h.1
    have W : (((1/10:ℚ)*(2-(b 0).lo)):ℝ)<(b 1).lo := by exact_mod_cast h.2
    push_cast at H W
    exact hD.2.2.2.2 ⟨H.trans_le (hv 0).1,by linarith only [W,(hv 0).1,(hv 1).1]⟩

def Safe (b : FaceBox) : Prop :=
  (b 0).hi<1 ∧ 0<(b 1).lo ∧ (b 1).hi<1 ∧ 0≤(b 2).lo ∧ (b 2).hi≤1

instance (b : FaceBox) : Decidable (Safe b) := by unfold Safe; infer_instance

def cost (i : Fin 3) (b : FaceBox) (axis : Fin 3) : ℚ := (b axis).radius*(numericSlope i b axis).range.absUpper

def Positive (i : Fin 3) (b : FaceBox) : Prop := (numericalMargin i b false).ok=true ∧
  0<(numericalMargin i b false).range.lo

def Taylor (i : Fin 3) (b : FaceBox) : Prop :=
  Safe b ∧ (numericalMargin i b true).ok=true ∧ (∀ j,(numericSlope i b j).ok=true) ∧
    cost i b 0+cost i b 1+cost i b 2<(numericalMargin i b true).range.lo

instance (i : Fin 3) (b : FaceBox) : Decidable (Positive i b) := by unfold Positive; infer_instance
instance (i : Fin 3) (b : FaceBox) : Decidable (Taylor i b) := by unfold Taylor; infer_instance

theorem positive_sound {i : Fin 3} {b : FaceBox} {v : Fin 3 → ℝ} (hb : Positive i b) (hv : b.Contains v) :
    0<realMargin criticalQ i v := by
  have H := numericalMargin_bounds i (CheckedInterval.input_bounds (hv 0))
    (CheckedInterval.input_bounds (hv 1)) (CheckedInterval.input_bounds (hv 2)) hb.1
  exact (show (0:ℝ)<(numericalMargin i b false).range.lo by exact_mod_cast hb.2).trans_le H.1

theorem taylor_sound {i : Fin 3} {b : FaceBox} {v : Fin 3 → ℝ} (hb : Taylor i b) (hv : b.Contains v) :
    0<realMargin criticalQ i v := by
  let d := seamBoxDirection b v
  let p := seamBoxPath b v
  let e : ℝ := (cost i b 0:ℝ)+(cost i b 1:ℝ)+(cost i b 2:ℝ)
  let D (s : ℝ) := d 0*slope criticalQ i (p s) (axisVector 0)+d 1*slope criticalQ i (p s) (axisVector 1)+
    d 2*slope criticalQ i (p s) (axisVector 2)
  apply seamBox_taylor_positive (F:=realMargin criticalQ i) (D:=D) (E:=e)
  · intro s hs
    have hP := seamBox_path_contains hv hs
    have hq₁ : 1<criticalQ :=
      (by norm_num : (1:ℝ)<((780239/492276:ℚ):ℝ)).trans_le criticalQ_tight_rational_bounds.1
    have hq₂ : criticalQ<2 := criticalQ_tight_rational_bounds.2.trans_lt (by norm_num)
    have hb0 : ((b 0).hi:ℝ)<1 := by exact_mod_cast hb.1.1
    have hb1 : (0:ℝ)<(b 1).lo := by exact_mod_cast hb.1.2.1
    have hb2 : ((b 1).hi:ℝ)<1 := by exact_mod_cast hb.1.2.2.1
    have hWeights (j : Fin 3) : 0<seamFaceRatios (p s 0) (p s 1) j := by
      fin_cases j
      · exact sub_pos.mpr ((hP 0).2.trans_lt hb0)
      · exact sub_pos.mpr ((hP 1).2.trans_lt hb2)
      · exact hb1.trans_le (hP 1).1
    have hT : p s 2∈Icc (0:ℝ) 1 :=
      ⟨(show (0:ℝ)≤(b 2).lo by exact_mod_cast hb.1.2.2.2.1).trans (hP 2).1,
        (hP 2).2.trans (by exact_mod_cast hb.1.2.2.2.2)⟩
    have H := hasDerivAt_realMargin (i:=i) hq₁ hq₂ (hasDerivAt_seamBoxPath b v s) hWeights hT
    rw [slope_linear] at H
    exact H
  · intro s hs
    have hP := seamBox_path_contains hv hs
    have term (axis : Fin 3) : |d axis*slope criticalQ i (p s) (axisVector axis)|≤(cost i b axis:ℝ) := by
      have H := numericSlope_bounds i axis hP (hb.2.2.1 axis)
      have hu := RatInterval.abs_le_upper H
      have hd := seamBox_abs_direction hv axis
      rw [abs_mul]
      unfold cost
      push_cast
      exact mul_le_mul hd hu (abs_nonneg _) ((abs_nonneg _).trans hd)
    dsimp only [D,e]
    linarith only [(abs_le.mp (term 0)).1,(abs_le.mp (term 1)).1,(abs_le.mp (term 2)).1]
  · have M := numericalMargin_bounds i (v:=seamBoxMid b) (CheckedInterval.point_bounds (faceBoxMidpoint (b 0)))
      (CheckedInterval.point_bounds (faceBoxMidpoint (b 1))) (CheckedInterval.point_bounds (faceBoxMidpoint (b 2))) hb.2.1
    have E : e<((numericalMargin i b true).range.lo:ℝ) := by dsimp [e]; exact_mod_cast hb.2.2.2
    exact E.trans_le M.1

def Valid (i : Fin 3) (b : FaceBox) : SeamWingIntervals.Tree → Prop
  | .skip => Outside b
  | .direct => Positive i b
  | .taylor => Taylor i b
  | .split axis left right => Valid i (b.split axis false) left ∧ Valid i (b.split axis true) right

instance validDecidable (i : Fin 3) (b : FaceBox) (tree : SeamWingIntervals.Tree) : Decidable (Valid i b tree) :=
  match tree with
  | .skip => inferInstanceAs (Decidable (Outside b))
  | .direct => inferInstanceAs (Decidable (Positive i b))
  | .taylor => inferInstanceAs (Decidable (Taylor i b))
  | .split axis left right =>
    @instDecidableAnd _ _ (validDecidable i (b.split axis false) left) (validDecidable i (b.split axis true) right)

theorem sound {i : Fin 3} {b : FaceBox} {tree : SeamWingIntervals.Tree} (h : Valid i b tree)
    {v : Fin 3 → ℝ} (hv : b.Contains v) (hD : seamWingParameters (v 0) (v 1)) : 0<realMargin criticalQ i v := by
  induction tree generalizing b with
  | skip => exact (outside_sound h hv hD).elim
  | direct => exact positive_sound h hv
  | taylor => exact taylor_sound h hv
  | split axis left right hl hr =>
      obtain ⟨side,hs⟩ := FaceBox.split_covers hv axis
      cases side
      · exact hl h.1 hs
      · exact hr h.2 hs


end SeamWingUnit

end HlawkaSchatten.Threshold
end

section
open Set
namespace HlawkaSchatten.Threshold
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 30000000
private def seamWing1Node_0010_Root : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(89/400:ℚ)⟩, ⟨(1/2:ℚ),(3/4:ℚ)⟩]
private def seamWing1Node_0010_0010Box0 : FaceBox := seamWing1Node_0010_Root.split 1 false
private def seamWing1Node_0010_00100Box0 : FaceBox := seamWing1Node_0010_0010Box0.split 2 false
private def seamWing1Node_0010_001000Box0 : FaceBox := seamWing1Node_0010_00100Box0.split 1 false
private def seamWing1Node_0010_0010000Box0 : FaceBox := seamWing1Node_0010_001000Box0.split 2 false
private def seamWing1Node_0010_00100000 : SeamWingIntervals.Tree := .split 1 (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor))) (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor)))
private theorem seamWing1Node_0010_00100000_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_0010000Box0 seamWing1Node_0010_00100000 := by decide +kernel
private def seamWing1Node_0010_0010000Box1 : FaceBox := seamWing1Node_0010_001000Box0.split 2 true
private def seamWing1Node_0010_00100001 : SeamWingIntervals.Tree := .split 1 (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor))) (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor)))
private theorem seamWing1Node_0010_00100001_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_0010000Box1 seamWing1Node_0010_00100001 := by decide +kernel
private def seamWing1Node_0010_0010000 : SeamWingIntervals.Tree := .split 2 seamWing1Node_0010_00100000 seamWing1Node_0010_00100001
private theorem seamWing1Node_0010_0010000_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_001000Box0 seamWing1Node_0010_0010000 := ⟨seamWing1Node_0010_00100000_valid,seamWing1Node_0010_00100001_valid⟩
private def seamWing1Node_0010_001000Box1 : FaceBox := seamWing1Node_0010_00100Box0.split 1 true
private def seamWing1Node_0010_0010001 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 2 (.taylor) (.taylor)) (.split 2 (.taylor) (.taylor))) (.split 1 (.split 2 (.taylor) (.taylor)) (.split 2 (.taylor) (.taylor)))
private theorem seamWing1Node_0010_0010001_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_001000Box1 seamWing1Node_0010_0010001 := by decide +kernel
private def seamWing1Node_0010_001000 : SeamWingIntervals.Tree := .split 1 seamWing1Node_0010_0010000 seamWing1Node_0010_0010001
private theorem seamWing1Node_0010_001000_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_00100Box0 seamWing1Node_0010_001000 := ⟨seamWing1Node_0010_0010000_valid,seamWing1Node_0010_0010001_valid⟩
private def seamWing1Node_0010_00100Box1 : FaceBox := seamWing1Node_0010_0010Box0.split 2 true
private def seamWing1Node_0010_001001Box0 : FaceBox := seamWing1Node_0010_00100Box1.split 1 false
private def seamWing1Node_0010_0010010Box0 : FaceBox := seamWing1Node_0010_001001Box0.split 2 false
private def seamWing1Node_0010_00100100Box0 : FaceBox := seamWing1Node_0010_0010010Box0.split 1 false
private def seamWing1Node_0010_001001000 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 2 (.taylor) (.taylor)) (.taylor)) (.split 1 (.split 2 (.taylor) (.taylor)) (.taylor))
private theorem seamWing1Node_0010_001001000_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_00100100Box0 seamWing1Node_0010_001001000 := by decide +kernel
private def seamWing1Node_0010_00100100Box1 : FaceBox := seamWing1Node_0010_0010010Box0.split 1 true
private def seamWing1Node_0010_001001001 : SeamWingIntervals.Tree := .split 2 (.split 1 (.taylor) (.taylor)) (.split 2 (.taylor) (.taylor))
private theorem seamWing1Node_0010_001001001_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_00100100Box1 seamWing1Node_0010_001001001 := by decide +kernel
private def seamWing1Node_0010_00100100 : SeamWingIntervals.Tree := .split 1 seamWing1Node_0010_001001000 seamWing1Node_0010_001001001
private theorem seamWing1Node_0010_00100100_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_0010010Box0 seamWing1Node_0010_00100100 := ⟨seamWing1Node_0010_001001000_valid,seamWing1Node_0010_001001001_valid⟩
private def seamWing1Node_0010_0010010Box1 : FaceBox := seamWing1Node_0010_001001Box0.split 2 true
private def seamWing1Node_0010_00100101Box0 : FaceBox := seamWing1Node_0010_0010010Box1.split 2 false
private def seamWing1Node_0010_001001010 : SeamWingIntervals.Tree := .split 1 (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor))) (.split 2 (.taylor) (.taylor))
private theorem seamWing1Node_0010_001001010_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_00100101Box0 seamWing1Node_0010_001001010 := by decide +kernel
private def seamWing1Node_0010_00100101Box1 : FaceBox := seamWing1Node_0010_0010010Box1.split 2 true
private def seamWing1Node_0010_001001011 : SeamWingIntervals.Tree := .split 1 (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor))) (.split 2 (.taylor) (.taylor))
private theorem seamWing1Node_0010_001001011_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_00100101Box1 seamWing1Node_0010_001001011 := by decide +kernel
private def seamWing1Node_0010_00100101 : SeamWingIntervals.Tree := .split 2 seamWing1Node_0010_001001010 seamWing1Node_0010_001001011
private theorem seamWing1Node_0010_00100101_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_0010010Box1 seamWing1Node_0010_00100101 := ⟨seamWing1Node_0010_001001010_valid,seamWing1Node_0010_001001011_valid⟩
private def seamWing1Node_0010_0010010 : SeamWingIntervals.Tree := .split 2 seamWing1Node_0010_00100100 seamWing1Node_0010_00100101
private theorem seamWing1Node_0010_0010010_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_001001Box0 seamWing1Node_0010_0010010 := ⟨seamWing1Node_0010_00100100_valid,seamWing1Node_0010_00100101_valid⟩
private def seamWing1Node_0010_001001Box1 : FaceBox := seamWing1Node_0010_00100Box1.split 1 true
private def seamWing1Node_0010_0010011Box0 : FaceBox := seamWing1Node_0010_001001Box1.split 2 false
private def seamWing1Node_0010_00100110 : SeamWingIntervals.Tree := .split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.split 2 (.taylor) (.taylor)) (.taylor))
private theorem seamWing1Node_0010_00100110_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_0010011Box0 seamWing1Node_0010_00100110 := by decide +kernel
private def seamWing1Node_0010_0010011Box1 : FaceBox := seamWing1Node_0010_001001Box1.split 2 true
private def seamWing1Node_0010_00100111 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 2 (.taylor) (.taylor)) (.taylor)) (.split 1 (.split 2 (.taylor) (.taylor)) (.taylor))
private theorem seamWing1Node_0010_00100111_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_0010011Box1 seamWing1Node_0010_00100111 := by decide +kernel
private def seamWing1Node_0010_0010011 : SeamWingIntervals.Tree := .split 2 seamWing1Node_0010_00100110 seamWing1Node_0010_00100111
private theorem seamWing1Node_0010_0010011_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_001001Box1 seamWing1Node_0010_0010011 := ⟨seamWing1Node_0010_00100110_valid,seamWing1Node_0010_00100111_valid⟩
private def seamWing1Node_0010_001001 : SeamWingIntervals.Tree := .split 1 seamWing1Node_0010_0010010 seamWing1Node_0010_0010011
private theorem seamWing1Node_0010_001001_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_00100Box1 seamWing1Node_0010_001001 := ⟨seamWing1Node_0010_0010010_valid,seamWing1Node_0010_0010011_valid⟩
private def seamWing1Node_0010_00100 : SeamWingIntervals.Tree := .split 2 seamWing1Node_0010_001000 seamWing1Node_0010_001001
private theorem seamWing1Node_0010_00100_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_0010Box0 seamWing1Node_0010_00100 := ⟨seamWing1Node_0010_001000_valid,seamWing1Node_0010_001001_valid⟩
private def seamWing1Node_0010_0010Box1 : FaceBox := seamWing1Node_0010_Root.split 1 true
private def seamWing1Node_0010_00101Box0 : FaceBox := seamWing1Node_0010_0010Box1.split 2 false
private def seamWing1Node_0010_001010Box0 : FaceBox := seamWing1Node_0010_00101Box0.split 1 false
private def seamWing1Node_0010_0010100 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 2 (.taylor) (.taylor)) (.split 2 (.taylor) (.taylor))) (.split 1 (.split 2 (.taylor) (.taylor)) (.split 2 (.taylor) (.taylor)))
private theorem seamWing1Node_0010_0010100_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_001010Box0 seamWing1Node_0010_0010100 := by decide +kernel
private def seamWing1Node_0010_001010Box1 : FaceBox := seamWing1Node_0010_00101Box0.split 1 true
private def seamWing1Node_0010_0010101 : SeamWingIntervals.Tree := .split 2 (.split 1 (.taylor) (.taylor)) (.split 2 (.taylor) (.taylor))
private theorem seamWing1Node_0010_0010101_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_001010Box1 seamWing1Node_0010_0010101 := by decide +kernel
private def seamWing1Node_0010_001010 : SeamWingIntervals.Tree := .split 1 seamWing1Node_0010_0010100 seamWing1Node_0010_0010101
private theorem seamWing1Node_0010_001010_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_00101Box0 seamWing1Node_0010_001010 := ⟨seamWing1Node_0010_0010100_valid,seamWing1Node_0010_0010101_valid⟩
private def seamWing1Node_0010_00101Box1 : FaceBox := seamWing1Node_0010_0010Box1.split 2 true
private def seamWing1Node_0010_001011Box0 : FaceBox := seamWing1Node_0010_00101Box1.split 2 false
private def seamWing1Node_0010_0010110 : SeamWingIntervals.Tree := .split 1 (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor))) (.split 2 (.taylor) (.taylor))
private theorem seamWing1Node_0010_0010110_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_001011Box0 seamWing1Node_0010_0010110 := by decide +kernel
private def seamWing1Node_0010_001011Box1 : FaceBox := seamWing1Node_0010_00101Box1.split 2 true
private def seamWing1Node_0010_0010111 : SeamWingIntervals.Tree := .split 1 (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor))) (.split 2 (.taylor) (.taylor))
private theorem seamWing1Node_0010_0010111_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_001011Box1 seamWing1Node_0010_0010111 := by decide +kernel
private def seamWing1Node_0010_001011 : SeamWingIntervals.Tree := .split 2 seamWing1Node_0010_0010110 seamWing1Node_0010_0010111
private theorem seamWing1Node_0010_001011_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_00101Box1 seamWing1Node_0010_001011 := ⟨seamWing1Node_0010_0010110_valid,seamWing1Node_0010_0010111_valid⟩
private def seamWing1Node_0010_00101 : SeamWingIntervals.Tree := .split 2 seamWing1Node_0010_001010 seamWing1Node_0010_001011
private theorem seamWing1Node_0010_00101_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_0010Box1 seamWing1Node_0010_00101 := ⟨seamWing1Node_0010_001010_valid,seamWing1Node_0010_001011_valid⟩
private def seamWing1Node_0010_0010 : SeamWingIntervals.Tree := .split 1 seamWing1Node_0010_00100 seamWing1Node_0010_00101
private theorem seamWing1Node_0010_0010_valid : SeamWingUnit.Valid 1 seamWing1Node_0010_Root seamWing1Node_0010_0010 := ⟨seamWing1Node_0010_00100_valid,seamWing1Node_0010_00101_valid⟩
theorem seam_wing_chart_1_subtree_0010_at {v : Fin 3 → ℝ} (hv : FaceBox.Contains ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(13/100:ℚ),(89/400:ℚ)⟩, ⟨(1/2:ℚ),(3/4:ℚ)⟩] v)
    (hD : seamWingParameters (v 0) (v 1)) : 0<SeamWingUnit.realMargin criticalQ 1 v :=
  SeamWingUnit.sound (i:=1) (b:=seamWing1Node_0010_Root) (tree:=seamWing1Node_0010_0010) seamWing1Node_0010_0010_valid hv hD
end HlawkaSchatten.Threshold

open HlawkaSchatten.Threshold

theorem seamWingGroup1_2_0 :
    ∀ h τ t : ℝ, 3/50 ≤ h → h ≤ 2/11 → 13/100 ≤ τ → τ ≤ 89/400 → 1/2 ≤ t → t ≤ 3/4 →
      h≤τ → (87/1250)*(2-h)≤τ → ¬(6/53<h ∧ (1/10)*(2-h)<τ) →
      let q := Real.log 3/Real.log 2
      let p := 1/(q-1)
      let a := -239/500-(227/250)*τ+(3277/1000)*h
      let b := 213/500+(713/500)*τ-(3237/1000)*h
      let β : Fin 3 → ℝ := ![a,b,1-a-b]
      let u : Fin 3 → ℝ := ![1-h,1-τ,τ]
      let x := t*u 1/u 0
      let y := (1-t)*u 1/u 2
      0<β 1+β 0*x^(p+1)+β 2*y^(p+1)-|x^p+y^p-1|^q := by
  intro h τ t hh₀ hh₁ hτ₀ hτ₁ ht₀ ht₁ hSort hSmall hRegular
  have hv : seamWing1Node_0010_Root.Contains ![h,τ,t] := by
    intro j
    fin_cases j <;> norm_num [seamWing1Node_0010_Root,RatInterval.Contains,Matrix.cons_val_two]
    · constructor <;> linarith only [hh₀,hh₁]
    · constructor <;> linarith only [hτ₀,hτ₁]
    · constructor <;> linarith only [ht₀,ht₁]
  have hP : seamWingParameters h τ :=
    ⟨⟨(by norm_num : (3/50:ℝ)≤3/50).trans hh₀,hh₁.trans (by norm_num : (2/11:ℝ)≤2/11)⟩,
      ⟨(by norm_num : (13/100:ℝ)≤13/100).trans hτ₀,hτ₁.trans (by norm_num : (89/400:ℝ)≤1/2)⟩,
      hSort,hSmall,hRegular⟩
  exact seam_wing_chart_1_subtree_0010_at hv hP


open Set
namespace HlawkaSchatten.Threshold
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 30000000
private def seamWing1Node_01_Root : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(89/400:ℚ),(63/200:ℚ)⟩, ⟨(0:ℚ),(1:ℚ)⟩]
private def seamWing1Node_01_01Box0 : FaceBox := seamWing1Node_01_Root.split 2 false
private def seamWing1Node_01_010Box0 : FaceBox := seamWing1Node_01_01Box0.split 1 false
private def seamWing1Node_01_0100Box0 : FaceBox := seamWing1Node_01_010Box0.split 2 false
private def seamWing1Node_01_01000Box0 : FaceBox := seamWing1Node_01_0100Box0.split 1 false
private def seamWing1Node_01_010000 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 2 (.taylor) (.taylor)) (.split 2 (.taylor) (.taylor))) (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor)))
private theorem seamWing1Node_01_010000_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01000Box0 seamWing1Node_01_010000 := by decide +kernel
private def seamWing1Node_01_01000Box1 : FaceBox := seamWing1Node_01_0100Box0.split 1 true
private def seamWing1Node_01_010001 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 2 (.taylor) (.taylor)) (.split 2 (.taylor) (.taylor))) (.split 2 (.taylor) (.taylor))
private theorem seamWing1Node_01_010001_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01000Box1 seamWing1Node_01_010001 := by decide +kernel
private def seamWing1Node_01_01000 : SeamWingIntervals.Tree := .split 1 seamWing1Node_01_010000 seamWing1Node_01_010001
private theorem seamWing1Node_01_01000_valid : SeamWingUnit.Valid 1 seamWing1Node_01_0100Box0 seamWing1Node_01_01000 := ⟨seamWing1Node_01_010000_valid,seamWing1Node_01_010001_valid⟩
private def seamWing1Node_01_0100Box1 : FaceBox := seamWing1Node_01_010Box0.split 2 true
private def seamWing1Node_01_01001Box0 : FaceBox := seamWing1Node_01_0100Box1.split 2 false
private def seamWing1Node_01_010010 : SeamWingIntervals.Tree := .split 1 (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor))) (.split 2 (.taylor) (.taylor))
private theorem seamWing1Node_01_010010_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01001Box0 seamWing1Node_01_010010 := by decide +kernel
private def seamWing1Node_01_01001Box1 : FaceBox := seamWing1Node_01_0100Box1.split 2 true
private def seamWing1Node_01_010011 : SeamWingIntervals.Tree := .split 1 (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor))) (.split 2 (.taylor) (.taylor))
private theorem seamWing1Node_01_010011_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01001Box1 seamWing1Node_01_010011 := by decide +kernel
private def seamWing1Node_01_01001 : SeamWingIntervals.Tree := .split 2 seamWing1Node_01_010010 seamWing1Node_01_010011
private theorem seamWing1Node_01_01001_valid : SeamWingUnit.Valid 1 seamWing1Node_01_0100Box1 seamWing1Node_01_01001 := ⟨seamWing1Node_01_010010_valid,seamWing1Node_01_010011_valid⟩
private def seamWing1Node_01_0100 : SeamWingIntervals.Tree := .split 2 seamWing1Node_01_01000 seamWing1Node_01_01001
private theorem seamWing1Node_01_0100_valid : SeamWingUnit.Valid 1 seamWing1Node_01_010Box0 seamWing1Node_01_0100 := ⟨seamWing1Node_01_01000_valid,seamWing1Node_01_01001_valid⟩
private def seamWing1Node_01_010Box1 : FaceBox := seamWing1Node_01_01Box0.split 1 true
private def seamWing1Node_01_0101Box0 : FaceBox := seamWing1Node_01_010Box1.split 2 false
private def seamWing1Node_01_01010 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 2 (.taylor) (.taylor)) (.split 2 (.taylor) (.taylor))) (.split 1 (.split 2 (.taylor) (.taylor)) (.taylor))
private theorem seamWing1Node_01_01010_valid : SeamWingUnit.Valid 1 seamWing1Node_01_0101Box0 seamWing1Node_01_01010 := by decide +kernel
private def seamWing1Node_01_0101Box1 : FaceBox := seamWing1Node_01_010Box1.split 2 true
private def seamWing1Node_01_01011 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 2 (.taylor) (.taylor)) (.taylor)) (.split 1 (.split 2 (.taylor) (.taylor)) (.split 2 (.taylor) (.taylor)))
private theorem seamWing1Node_01_01011_valid : SeamWingUnit.Valid 1 seamWing1Node_01_0101Box1 seamWing1Node_01_01011 := by decide +kernel
private def seamWing1Node_01_0101 : SeamWingIntervals.Tree := .split 2 seamWing1Node_01_01010 seamWing1Node_01_01011
private theorem seamWing1Node_01_0101_valid : SeamWingUnit.Valid 1 seamWing1Node_01_010Box1 seamWing1Node_01_0101 := ⟨seamWing1Node_01_01010_valid,seamWing1Node_01_01011_valid⟩
private def seamWing1Node_01_010 : SeamWingIntervals.Tree := .split 1 seamWing1Node_01_0100 seamWing1Node_01_0101
private theorem seamWing1Node_01_010_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01Box0 seamWing1Node_01_010 := ⟨seamWing1Node_01_0100_valid,seamWing1Node_01_0101_valid⟩
private def seamWing1Node_01_01Box1 : FaceBox := seamWing1Node_01_Root.split 2 true
private def seamWing1Node_01_011Box0 : FaceBox := seamWing1Node_01_01Box1.split 2 false
private def seamWing1Node_01_0110Box0 : FaceBox := seamWing1Node_01_011Box0.split 2 false
private def seamWing1Node_01_01100Box0 : FaceBox := seamWing1Node_01_0110Box0.split 1 false
private def seamWing1Node_01_011000 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 2 (.taylor) (.taylor)) (.taylor)) (.split 1 (.split 2 (.taylor) (.taylor)) (.taylor))
private theorem seamWing1Node_01_011000_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01100Box0 seamWing1Node_01_011000 := by decide +kernel
private def seamWing1Node_01_01100Box1 : FaceBox := seamWing1Node_01_0110Box0.split 1 true
private def seamWing1Node_01_011001 : SeamWingIntervals.Tree := .split 2 (.split 1 (.taylor) (.direct)) (.split 1 (.taylor) (.direct))
private theorem seamWing1Node_01_011001_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01100Box1 seamWing1Node_01_011001 := by decide +kernel
private def seamWing1Node_01_01100 : SeamWingIntervals.Tree := .split 1 seamWing1Node_01_011000 seamWing1Node_01_011001
private theorem seamWing1Node_01_01100_valid : SeamWingUnit.Valid 1 seamWing1Node_01_0110Box0 seamWing1Node_01_01100 := ⟨seamWing1Node_01_011000_valid,seamWing1Node_01_011001_valid⟩
private def seamWing1Node_01_0110Box1 : FaceBox := seamWing1Node_01_011Box0.split 2 true
private def seamWing1Node_01_01101Box0 : FaceBox := seamWing1Node_01_0110Box1.split 1 false
private def seamWing1Node_01_011010 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 2 (.taylor) (.taylor)) (.taylor)) (.split 1 (.split 2 (.taylor) (.taylor)) (.split 2 (.taylor) (.direct)))
private theorem seamWing1Node_01_011010_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01101Box0 seamWing1Node_01_011010 := by decide +kernel
private def seamWing1Node_01_01101Box1 : FaceBox := seamWing1Node_01_0110Box1.split 1 true
private def seamWing1Node_01_011011 : SeamWingIntervals.Tree := .split 2 (.split 1 (.taylor) (.direct)) (.split 1 (.direct) (.split 2 (.direct) (.direct)))
private theorem seamWing1Node_01_011011_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01101Box1 seamWing1Node_01_011011 := by decide +kernel
private def seamWing1Node_01_01101 : SeamWingIntervals.Tree := .split 1 seamWing1Node_01_011010 seamWing1Node_01_011011
private theorem seamWing1Node_01_01101_valid : SeamWingUnit.Valid 1 seamWing1Node_01_0110Box1 seamWing1Node_01_01101 := ⟨seamWing1Node_01_011010_valid,seamWing1Node_01_011011_valid⟩
private def seamWing1Node_01_0110 : SeamWingIntervals.Tree := .split 2 seamWing1Node_01_01100 seamWing1Node_01_01101
private theorem seamWing1Node_01_0110_valid : SeamWingUnit.Valid 1 seamWing1Node_01_011Box0 seamWing1Node_01_0110 := ⟨seamWing1Node_01_01100_valid,seamWing1Node_01_01101_valid⟩
private def seamWing1Node_01_011Box1 : FaceBox := seamWing1Node_01_01Box1.split 2 true
private def seamWing1Node_01_0111Box0 : FaceBox := seamWing1Node_01_011Box1.split 2 false
private def seamWing1Node_01_01110Box0 : FaceBox := seamWing1Node_01_0111Box0.split 2 false
private def seamWing1Node_01_011100Box0 : FaceBox := seamWing1Node_01_01110Box0.split 1 false
private def seamWing1Node_01_0111000 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 0 (.direct) (.skip)) (.direct)) (.split 1 (.split 0 (.direct) (.skip)) (.split 0 (.direct) (.skip)))
private theorem seamWing1Node_01_0111000_valid : SeamWingUnit.Valid 1 seamWing1Node_01_011100Box0 seamWing1Node_01_0111000 := by decide +kernel
private def seamWing1Node_01_011100Box1 : FaceBox := seamWing1Node_01_01110Box0.split 1 true
private def seamWing1Node_01_0111001 : SeamWingIntervals.Tree := .split 2 (.split 1 (.taylor) (.taylor)) (.split 0 (.direct) (.skip))
private theorem seamWing1Node_01_0111001_valid : SeamWingUnit.Valid 1 seamWing1Node_01_011100Box1 seamWing1Node_01_0111001 := by decide +kernel
private def seamWing1Node_01_011100 : SeamWingIntervals.Tree := .split 1 seamWing1Node_01_0111000 seamWing1Node_01_0111001
private theorem seamWing1Node_01_011100_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01110Box0 seamWing1Node_01_011100 := ⟨seamWing1Node_01_0111000_valid,seamWing1Node_01_0111001_valid⟩
private def seamWing1Node_01_01110Box1 : FaceBox := seamWing1Node_01_0111Box0.split 2 true
private def seamWing1Node_01_011101Box0 : FaceBox := seamWing1Node_01_01110Box1.split 1 false
private def seamWing1Node_01_0111010 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 0 (.direct) (.skip)) (.split 0 (.direct) (.skip))) (.split 0 (.split 1 (.direct) (.taylor)) (.skip))
private theorem seamWing1Node_01_0111010_valid : SeamWingUnit.Valid 1 seamWing1Node_01_011101Box0 seamWing1Node_01_0111010 := by decide +kernel
private def seamWing1Node_01_011101Box1 : FaceBox := seamWing1Node_01_01110Box1.split 1 true
private def seamWing1Node_01_0111011 : SeamWingIntervals.Tree := .split 2 (.split 0 (.taylor) (.skip)) (.split 0 (.taylor) (.skip))
private theorem seamWing1Node_01_0111011_valid : SeamWingUnit.Valid 1 seamWing1Node_01_011101Box1 seamWing1Node_01_0111011 := by decide +kernel
private def seamWing1Node_01_011101 : SeamWingIntervals.Tree := .split 1 seamWing1Node_01_0111010 seamWing1Node_01_0111011
private theorem seamWing1Node_01_011101_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01110Box1 seamWing1Node_01_011101 := ⟨seamWing1Node_01_0111010_valid,seamWing1Node_01_0111011_valid⟩
private def seamWing1Node_01_01110 : SeamWingIntervals.Tree := .split 2 seamWing1Node_01_011100 seamWing1Node_01_011101
private theorem seamWing1Node_01_01110_valid : SeamWingUnit.Valid 1 seamWing1Node_01_0111Box0 seamWing1Node_01_01110 := ⟨seamWing1Node_01_011100_valid,seamWing1Node_01_011101_valid⟩
private def seamWing1Node_01_0111Box1 : FaceBox := seamWing1Node_01_011Box1.split 2 true
private def seamWing1Node_01_01111Box0 : FaceBox := seamWing1Node_01_0111Box1.split 2 false
private def seamWing1Node_01_011110Box0 : FaceBox := seamWing1Node_01_01111Box0.split 1 false
private def seamWing1Node_01_0111100 : SeamWingIntervals.Tree := .split 2 (.split 0 (.split 1 (.taylor) (.taylor)) (.skip)) (.split 0 (.split 2 (.taylor) (.taylor)) (.skip))
private theorem seamWing1Node_01_0111100_valid : SeamWingUnit.Valid 1 seamWing1Node_01_011110Box0 seamWing1Node_01_0111100 := by decide +kernel
private def seamWing1Node_01_011110Box1 : FaceBox := seamWing1Node_01_01111Box0.split 1 true
private def seamWing1Node_01_0111101 : SeamWingIntervals.Tree := .split 0 (.split 2 (.taylor) (.taylor)) (.skip)
private theorem seamWing1Node_01_0111101_valid : SeamWingUnit.Valid 1 seamWing1Node_01_011110Box1 seamWing1Node_01_0111101 := by decide +kernel
private def seamWing1Node_01_011110 : SeamWingIntervals.Tree := .split 1 seamWing1Node_01_0111100 seamWing1Node_01_0111101
private theorem seamWing1Node_01_011110_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01111Box0 seamWing1Node_01_011110 := ⟨seamWing1Node_01_0111100_valid,seamWing1Node_01_0111101_valid⟩
private def seamWing1Node_01_01111Box1 : FaceBox := seamWing1Node_01_0111Box1.split 2 true
private def seamWing1Node_01_011111 : SeamWingIntervals.Tree := .split 0 (.split 2 (.split 0 (.taylor) (.split 1 (.taylor) (.taylor))) (.split 0 (.taylor) (.split 1 (.taylor) (.taylor)))) (.skip)
private theorem seamWing1Node_01_011111_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01111Box1 seamWing1Node_01_011111 := by decide +kernel
private def seamWing1Node_01_01111 : SeamWingIntervals.Tree := .split 2 seamWing1Node_01_011110 seamWing1Node_01_011111
private theorem seamWing1Node_01_01111_valid : SeamWingUnit.Valid 1 seamWing1Node_01_0111Box1 seamWing1Node_01_01111 := ⟨seamWing1Node_01_011110_valid,seamWing1Node_01_011111_valid⟩
private def seamWing1Node_01_0111 : SeamWingIntervals.Tree := .split 2 seamWing1Node_01_01110 seamWing1Node_01_01111
private theorem seamWing1Node_01_0111_valid : SeamWingUnit.Valid 1 seamWing1Node_01_011Box1 seamWing1Node_01_0111 := ⟨seamWing1Node_01_01110_valid,seamWing1Node_01_01111_valid⟩
private def seamWing1Node_01_011 : SeamWingIntervals.Tree := .split 2 seamWing1Node_01_0110 seamWing1Node_01_0111
private theorem seamWing1Node_01_011_valid : SeamWingUnit.Valid 1 seamWing1Node_01_01Box1 seamWing1Node_01_011 := ⟨seamWing1Node_01_0110_valid,seamWing1Node_01_0111_valid⟩
private def seamWing1Node_01_01 : SeamWingIntervals.Tree := .split 2 seamWing1Node_01_010 seamWing1Node_01_011
private theorem seamWing1Node_01_01_valid : SeamWingUnit.Valid 1 seamWing1Node_01_Root seamWing1Node_01_01 := ⟨seamWing1Node_01_010_valid,seamWing1Node_01_011_valid⟩
theorem seam_wing_chart_1_subtree_01_at {v : Fin 3 → ℝ} (hv : FaceBox.Contains ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(89/400:ℚ),(63/200:ℚ)⟩, ⟨(0:ℚ),(1:ℚ)⟩] v)
    (hD : seamWingParameters (v 0) (v 1)) : 0<SeamWingUnit.realMargin criticalQ 1 v :=
  SeamWingUnit.sound (i:=1) (b:=seamWing1Node_01_Root) (tree:=seamWing1Node_01_01) seamWing1Node_01_01_valid hv hD
end HlawkaSchatten.Threshold

open HlawkaSchatten.Threshold

theorem seamWingGroup1_2_1 :
    ∀ h τ t : ℝ, 3/50 ≤ h → h ≤ 2/11 → 89/400 ≤ τ → τ ≤ 63/200 → 0 ≤ t → t ≤ 1 →
      h≤τ → (87/1250)*(2-h)≤τ → ¬(6/53<h ∧ (1/10)*(2-h)<τ) →
      let q := Real.log 3/Real.log 2
      let p := 1/(q-1)
      let a := -239/500-(227/250)*τ+(3277/1000)*h
      let b := 213/500+(713/500)*τ-(3237/1000)*h
      let β : Fin 3 → ℝ := ![a,b,1-a-b]
      let u : Fin 3 → ℝ := ![1-h,1-τ,τ]
      let x := t*u 1/u 0
      let y := (1-t)*u 1/u 2
      0<β 1+β 0*x^(p+1)+β 2*y^(p+1)-|x^p+y^p-1|^q := by
  intro h τ t hh₀ hh₁ hτ₀ hτ₁ ht₀ ht₁ hSort hSmall hRegular
  have hv : seamWing1Node_01_Root.Contains ![h,τ,t] := by
    intro j
    fin_cases j <;> norm_num [seamWing1Node_01_Root,RatInterval.Contains,Matrix.cons_val_two]
    · constructor <;> linarith only [hh₀,hh₁]
    · constructor <;> linarith only [hτ₀,hτ₁]
    · constructor <;> linarith only [ht₀,ht₁]
  have hP : seamWingParameters h τ :=
    ⟨⟨(by norm_num : (3/50:ℝ)≤3/50).trans hh₀,hh₁.trans (by norm_num : (2/11:ℝ)≤2/11)⟩,
      ⟨(by norm_num : (13/100:ℝ)≤89/400).trans hτ₀,hτ₁.trans (by norm_num : (63/200:ℝ)≤1/2)⟩,
      hSort,hSmall,hRegular⟩
  exact seam_wing_chart_1_subtree_01_at hv hP


open Set
namespace HlawkaSchatten.Threshold
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 30000000
private def seamWing1Node_1_Root : FaceBox := ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(63/200:ℚ),(1/2:ℚ)⟩, ⟨(0:ℚ),(1:ℚ)⟩]
private def seamWing1Node_1_1Box0 : FaceBox := seamWing1Node_1_Root.split 2 false
private def seamWing1Node_1_10Box0 : FaceBox := seamWing1Node_1_1Box0.split 1 false
private def seamWing1Node_1_100Box0 : FaceBox := seamWing1Node_1_10Box0.split 2 false
private def seamWing1Node_1_1000 : SeamWingIntervals.Tree := .split 1 (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.taylor))) (.split 2 (.split 1 (.taylor) (.taylor)) (.split 1 (.taylor) (.direct)))
private theorem seamWing1Node_1_1000_valid : SeamWingUnit.Valid 1 seamWing1Node_1_100Box0 seamWing1Node_1_1000 := by decide +kernel
private def seamWing1Node_1_100Box1 : FaceBox := seamWing1Node_1_10Box0.split 2 true
private def seamWing1Node_1_1001 : SeamWingIntervals.Tree := .split 1 (.split 2 (.split 1 (.taylor) (.taylor)) (.split 2 (.taylor) (.direct))) (.split 2 (.direct) (.direct))
private theorem seamWing1Node_1_1001_valid : SeamWingUnit.Valid 1 seamWing1Node_1_100Box1 seamWing1Node_1_1001 := by decide +kernel
private def seamWing1Node_1_100 : SeamWingIntervals.Tree := .split 2 seamWing1Node_1_1000 seamWing1Node_1_1001
private theorem seamWing1Node_1_100_valid : SeamWingUnit.Valid 1 seamWing1Node_1_10Box0 seamWing1Node_1_100 := ⟨seamWing1Node_1_1000_valid,seamWing1Node_1_1001_valid⟩
private def seamWing1Node_1_10Box1 : FaceBox := seamWing1Node_1_1Box0.split 1 true
private def seamWing1Node_1_101 : SeamWingIntervals.Tree := .split 2 (.split 1 (.split 2 (.taylor) (.direct)) (.direct)) (.split 1 (.direct) (.split 2 (.direct) (.direct)))
private theorem seamWing1Node_1_101_valid : SeamWingUnit.Valid 1 seamWing1Node_1_10Box1 seamWing1Node_1_101 := by decide +kernel
private def seamWing1Node_1_10 : SeamWingIntervals.Tree := .split 1 seamWing1Node_1_100 seamWing1Node_1_101
private theorem seamWing1Node_1_10_valid : SeamWingUnit.Valid 1 seamWing1Node_1_1Box0 seamWing1Node_1_10 := ⟨seamWing1Node_1_100_valid,seamWing1Node_1_101_valid⟩
private def seamWing1Node_1_1Box1 : FaceBox := seamWing1Node_1_Root.split 2 true
private def seamWing1Node_1_11Box0 : FaceBox := seamWing1Node_1_1Box1.split 2 false
private def seamWing1Node_1_110Box0 : FaceBox := seamWing1Node_1_11Box0.split 1 false
private def seamWing1Node_1_1100Box0 : FaceBox := seamWing1Node_1_110Box0.split 2 false
private def seamWing1Node_1_11000 : SeamWingIntervals.Tree := .split 1 (.direct) (.split 2 (.direct) (.direct))
private theorem seamWing1Node_1_11000_valid : SeamWingUnit.Valid 1 seamWing1Node_1_1100Box0 seamWing1Node_1_11000 := by decide +kernel
private def seamWing1Node_1_1100Box1 : FaceBox := seamWing1Node_1_110Box0.split 2 true
private def seamWing1Node_1_11001Box0 : FaceBox := seamWing1Node_1_1100Box1.split 1 false
private def seamWing1Node_1_110010 : SeamWingIntervals.Tree := .split 2 (.split 1 (.direct) (.direct)) (.split 1 (.split 2 (.direct) (.taylor)) (.taylor))
private theorem seamWing1Node_1_110010_valid : SeamWingUnit.Valid 1 seamWing1Node_1_11001Box0 seamWing1Node_1_110010 := by decide +kernel
private def seamWing1Node_1_11001Box1 : FaceBox := seamWing1Node_1_1100Box1.split 1 true
private def seamWing1Node_1_110011 : SeamWingIntervals.Tree := .split 2 (.split 1 (.taylor) (.taylor)) (.split 0 (.direct) (.skip))
private theorem seamWing1Node_1_110011_valid : SeamWingUnit.Valid 1 seamWing1Node_1_11001Box1 seamWing1Node_1_110011 := by decide +kernel
private def seamWing1Node_1_11001 : SeamWingIntervals.Tree := .split 1 seamWing1Node_1_110010 seamWing1Node_1_110011
private theorem seamWing1Node_1_11001_valid : SeamWingUnit.Valid 1 seamWing1Node_1_1100Box1 seamWing1Node_1_11001 := ⟨seamWing1Node_1_110010_valid,seamWing1Node_1_110011_valid⟩
private def seamWing1Node_1_1100 : SeamWingIntervals.Tree := .split 2 seamWing1Node_1_11000 seamWing1Node_1_11001
private theorem seamWing1Node_1_1100_valid : SeamWingUnit.Valid 1 seamWing1Node_1_110Box0 seamWing1Node_1_1100 := ⟨seamWing1Node_1_11000_valid,seamWing1Node_1_11001_valid⟩
private def seamWing1Node_1_110Box1 : FaceBox := seamWing1Node_1_11Box0.split 1 true
private def seamWing1Node_1_1101Box0 : FaceBox := seamWing1Node_1_110Box1.split 2 false
private def seamWing1Node_1_11010 : SeamWingIntervals.Tree := .split 1 (.split 2 (.direct) (.split 0 (.direct) (.skip))) (.split 2 (.taylor) (.split 0 (.direct) (.skip)))
private theorem seamWing1Node_1_11010_valid : SeamWingUnit.Valid 1 seamWing1Node_1_1101Box0 seamWing1Node_1_11010 := by decide +kernel
private def seamWing1Node_1_1101Box1 : FaceBox := seamWing1Node_1_110Box1.split 2 true
private def seamWing1Node_1_11011 : SeamWingIntervals.Tree := .split 1 (.split 2 (.split 0 (.direct) (.skip)) (.split 0 (.direct) (.skip))) (.split 0 (.taylor) (.skip))
private theorem seamWing1Node_1_11011_valid : SeamWingUnit.Valid 1 seamWing1Node_1_1101Box1 seamWing1Node_1_11011 := by decide +kernel
private def seamWing1Node_1_1101 : SeamWingIntervals.Tree := .split 2 seamWing1Node_1_11010 seamWing1Node_1_11011
private theorem seamWing1Node_1_1101_valid : SeamWingUnit.Valid 1 seamWing1Node_1_110Box1 seamWing1Node_1_1101 := ⟨seamWing1Node_1_11010_valid,seamWing1Node_1_11011_valid⟩
private def seamWing1Node_1_110 : SeamWingIntervals.Tree := .split 1 seamWing1Node_1_1100 seamWing1Node_1_1101
private theorem seamWing1Node_1_110_valid : SeamWingUnit.Valid 1 seamWing1Node_1_11Box0 seamWing1Node_1_110 := ⟨seamWing1Node_1_1100_valid,seamWing1Node_1_1101_valid⟩
private def seamWing1Node_1_11Box1 : FaceBox := seamWing1Node_1_1Box1.split 2 true
private def seamWing1Node_1_111Box0 : FaceBox := seamWing1Node_1_11Box1.split 2 false
private def seamWing1Node_1_1110Box0 : FaceBox := seamWing1Node_1_111Box0.split 1 false
private def seamWing1Node_1_11100Box0 : FaceBox := seamWing1Node_1_1110Box0.split 2 false
private def seamWing1Node_1_111000 : SeamWingIntervals.Tree := .split 1 (.split 0 (.taylor) (.skip)) (.split 0 (.taylor) (.skip))
private theorem seamWing1Node_1_111000_valid : SeamWingUnit.Valid 1 seamWing1Node_1_11100Box0 seamWing1Node_1_111000 := by decide +kernel
private def seamWing1Node_1_11100Box1 : FaceBox := seamWing1Node_1_1110Box0.split 2 true
private def seamWing1Node_1_111001 : SeamWingIntervals.Tree := .split 1 (.split 0 (.split 2 (.taylor) (.taylor)) (.skip)) (.split 0 (.taylor) (.skip))
private theorem seamWing1Node_1_111001_valid : SeamWingUnit.Valid 1 seamWing1Node_1_11100Box1 seamWing1Node_1_111001 := by decide +kernel
private def seamWing1Node_1_11100 : SeamWingIntervals.Tree := .split 2 seamWing1Node_1_111000 seamWing1Node_1_111001
private theorem seamWing1Node_1_11100_valid : SeamWingUnit.Valid 1 seamWing1Node_1_1110Box0 seamWing1Node_1_11100 := ⟨seamWing1Node_1_111000_valid,seamWing1Node_1_111001_valid⟩
private def seamWing1Node_1_1110Box1 : FaceBox := seamWing1Node_1_111Box0.split 1 true
private def seamWing1Node_1_11101 : SeamWingIntervals.Tree := .split 0 (.split 2 (.split 1 (.taylor) (.taylor)) (.taylor)) (.skip)
private theorem seamWing1Node_1_11101_valid : SeamWingUnit.Valid 1 seamWing1Node_1_1110Box1 seamWing1Node_1_11101 := by decide +kernel
private def seamWing1Node_1_1110 : SeamWingIntervals.Tree := .split 1 seamWing1Node_1_11100 seamWing1Node_1_11101
private theorem seamWing1Node_1_1110_valid : SeamWingUnit.Valid 1 seamWing1Node_1_111Box0 seamWing1Node_1_1110 := ⟨seamWing1Node_1_11100_valid,seamWing1Node_1_11101_valid⟩
private def seamWing1Node_1_111Box1 : FaceBox := seamWing1Node_1_11Box1.split 2 true
private def seamWing1Node_1_1111Box0 : FaceBox := seamWing1Node_1_111Box1.split 1 false
private def seamWing1Node_1_11110 : SeamWingIntervals.Tree := .split 2 (.split 0 (.split 1 (.split 2 (.taylor) (.taylor)) (.taylor)) (.skip)) (.split 0 (.split 0 (.taylor) (.taylor)) (.skip))
private theorem seamWing1Node_1_11110_valid : SeamWingUnit.Valid 1 seamWing1Node_1_1111Box0 seamWing1Node_1_11110 := by decide +kernel
private def seamWing1Node_1_1111Box1 : FaceBox := seamWing1Node_1_111Box1.split 1 true
private def seamWing1Node_1_11111 : SeamWingIntervals.Tree := .split 0 (.split 0 (.taylor) (.taylor)) (.skip)
private theorem seamWing1Node_1_11111_valid : SeamWingUnit.Valid 1 seamWing1Node_1_1111Box1 seamWing1Node_1_11111 := by decide +kernel
private def seamWing1Node_1_1111 : SeamWingIntervals.Tree := .split 1 seamWing1Node_1_11110 seamWing1Node_1_11111
private theorem seamWing1Node_1_1111_valid : SeamWingUnit.Valid 1 seamWing1Node_1_111Box1 seamWing1Node_1_1111 := ⟨seamWing1Node_1_11110_valid,seamWing1Node_1_11111_valid⟩
private def seamWing1Node_1_111 : SeamWingIntervals.Tree := .split 2 seamWing1Node_1_1110 seamWing1Node_1_1111
private theorem seamWing1Node_1_111_valid : SeamWingUnit.Valid 1 seamWing1Node_1_11Box1 seamWing1Node_1_111 := ⟨seamWing1Node_1_1110_valid,seamWing1Node_1_1111_valid⟩
private def seamWing1Node_1_11 : SeamWingIntervals.Tree := .split 2 seamWing1Node_1_110 seamWing1Node_1_111
private theorem seamWing1Node_1_11_valid : SeamWingUnit.Valid 1 seamWing1Node_1_1Box1 seamWing1Node_1_11 := ⟨seamWing1Node_1_110_valid,seamWing1Node_1_111_valid⟩
private def seamWing1Node_1_1 : SeamWingIntervals.Tree := .split 2 seamWing1Node_1_10 seamWing1Node_1_11
private theorem seamWing1Node_1_1_valid : SeamWingUnit.Valid 1 seamWing1Node_1_Root seamWing1Node_1_1 := ⟨seamWing1Node_1_10_valid,seamWing1Node_1_11_valid⟩
theorem seam_wing_chart_1_subtree_1_at {v : Fin 3 → ℝ} (hv : FaceBox.Contains ![⟨(3/50:ℚ),(2/11:ℚ)⟩, ⟨(63/200:ℚ),(1/2:ℚ)⟩, ⟨(0:ℚ),(1:ℚ)⟩] v)
    (hD : seamWingParameters (v 0) (v 1)) : 0<SeamWingUnit.realMargin criticalQ 1 v :=
  SeamWingUnit.sound (i:=1) (b:=seamWing1Node_1_Root) (tree:=seamWing1Node_1_1) seamWing1Node_1_1_valid hv hD
end HlawkaSchatten.Threshold

open HlawkaSchatten.Threshold

theorem seamWingGroup1_2_2 :
    ∀ h τ t : ℝ, 3/50 ≤ h → h ≤ 2/11 → 63/200 ≤ τ → τ ≤ 1/2 → 0 ≤ t → t ≤ 1 →
      h≤τ → (87/1250)*(2-h)≤τ → ¬(6/53<h ∧ (1/10)*(2-h)<τ) →
      let q := Real.log 3/Real.log 2
      let p := 1/(q-1)
      let a := -239/500-(227/250)*τ+(3277/1000)*h
      let b := 213/500+(713/500)*τ-(3237/1000)*h
      let β : Fin 3 → ℝ := ![a,b,1-a-b]
      let u : Fin 3 → ℝ := ![1-h,1-τ,τ]
      let x := t*u 1/u 0
      let y := (1-t)*u 1/u 2
      0<β 1+β 0*x^(p+1)+β 2*y^(p+1)-|x^p+y^p-1|^q := by
  intro h τ t hh₀ hh₁ hτ₀ hτ₁ ht₀ ht₁ hSort hSmall hRegular
  have hv : seamWing1Node_1_Root.Contains ![h,τ,t] := by
    intro j
    fin_cases j <;> norm_num [seamWing1Node_1_Root,RatInterval.Contains,Matrix.cons_val_two]
    · constructor <;> linarith only [hh₀,hh₁]
    · constructor <;> linarith only [hτ₀,hτ₁]
    · constructor <;> linarith only [ht₀,ht₁]
  have hP : seamWingParameters h τ :=
    ⟨⟨(by norm_num : (3/50:ℝ)≤3/50).trans hh₀,hh₁.trans (by norm_num : (2/11:ℝ)≤2/11)⟩,
      ⟨(by norm_num : (13/100:ℝ)≤63/200).trans hτ₀,hτ₁.trans (by norm_num : (1/2:ℝ)≤1/2)⟩,
      hSort,hSmall,hRegular⟩
  exact seam_wing_chart_1_subtree_1_at hv hP

theorem solution :
    (∀ h τ t : ℝ, 3/50 ≤ h → h ≤ 2/11 → 13/100 ≤ τ → τ ≤ 89/400 → 1/2 ≤ t → t ≤ 3/4 →
      h≤τ → (87/1250)*(2-h)≤τ → ¬(6/53<h ∧ (1/10)*(2-h)<τ) →
      let q := Real.log 3/Real.log 2
      let p := 1/(q-1)
      let a := -239/500-(227/250)*τ+(3277/1000)*h
      let b := 213/500+(713/500)*τ-(3237/1000)*h
      let β : Fin 3 → ℝ := ![a,b,1-a-b]
      let u : Fin 3 → ℝ := ![1-h,1-τ,τ]
      let x := t*u 1/u 0
      let y := (1-t)*u 1/u 2
      0<β 1+β 0*x^(p+1)+β 2*y^(p+1)-|x^p+y^p-1|^q)
    ∧ (∀ h τ t : ℝ, 3/50 ≤ h → h ≤ 2/11 → 89/400 ≤ τ → τ ≤ 63/200 → 0 ≤ t → t ≤ 1 →
      h≤τ → (87/1250)*(2-h)≤τ → ¬(6/53<h ∧ (1/10)*(2-h)<τ) →
      let q := Real.log 3/Real.log 2
      let p := 1/(q-1)
      let a := -239/500-(227/250)*τ+(3277/1000)*h
      let b := 213/500+(713/500)*τ-(3237/1000)*h
      let β : Fin 3 → ℝ := ![a,b,1-a-b]
      let u : Fin 3 → ℝ := ![1-h,1-τ,τ]
      let x := t*u 1/u 0
      let y := (1-t)*u 1/u 2
      0<β 1+β 0*x^(p+1)+β 2*y^(p+1)-|x^p+y^p-1|^q)
    ∧ (∀ h τ t : ℝ, 3/50 ≤ h → h ≤ 2/11 → 63/200 ≤ τ → τ ≤ 1/2 → 0 ≤ t → t ≤ 1 →
      h≤τ → (87/1250)*(2-h)≤τ → ¬(6/53<h ∧ (1/10)*(2-h)<τ) →
      let q := Real.log 3/Real.log 2
      let p := 1/(q-1)
      let a := -239/500-(227/250)*τ+(3277/1000)*h
      let b := 213/500+(713/500)*τ-(3237/1000)*h
      let β : Fin 3 → ℝ := ![a,b,1-a-b]
      let u : Fin 3 → ℝ := ![1-h,1-τ,τ]
      let x := t*u 1/u 0
      let y := (1-t)*u 1/u 2
      0<β 1+β 0*x^(p+1)+β 2*y^(p+1)-|x^p+y^p-1|^q) := ⟨seamWingGroup1_2_0,seamWingGroup1_2_1,seamWingGroup1_2_2⟩
end

#print axioms solution
